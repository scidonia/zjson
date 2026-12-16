"""PEP 517 build backend for the ``zjson`` wheel.

The parser, direct CPython materializer, and encoder are the JSON
implementation in the pinned zigolean library.  This backend compiles those
Zig translation units into the private shared object ``_zigolean_json`` and
packages it under the public ``zjson`` package.

Environment:

``ZIGOLEAN_ROOT``
    Required path to the pinned zigolean source checkout.
``ZIGOLEAN_ZIG``
    The Zig executable (default ``zig`` on ``PATH``).
``ZIGOLEAN_MANYLINUX_GLIBC``
    The glibc target written into the wheel tag (default ``2.17``).
"""

from __future__ import annotations

import base64
import hashlib
import os
import platform
import subprocess
import sys
import sysconfig
import tempfile
import zipfile
from pathlib import Path

NAME = "zjson"
DIST = "zjson"
VERSION = "0.1.0"
SUMMARY = "A Zig JSON parser and serializer built to the zigolean specification"
REQUIRES_PYTHON = ">=3.12,<3.13"

HERE = Path(__file__).resolve().parent
PACKAGE_SOURCE = HERE / "src" / "zjson" / "__init__.py"

# Paths relative to ZIGOLEAN_ROOT.  These are the JSON implementation files
# pinned by zigolean; zjson does not carry a second copy of the parser.
SOURCE_RELATIVE = [
    "python/src/zigolean_json_ext.zig",
    "Zigolean/ReleaseFast/Export/tape_flat.zig",
    "Zigolean/ReleaseFast/Export/tape_fallback.zig",
    "Zigolean/ReleaseFast/Export/tape_s1.zig",
    "Zigolean/ReleaseFast/Export/tape_entry.zig",
    "Zigolean/ReleaseFast/Export/tape_escape.zig",
    "Zigolean/ReleaseFast/Export/tape_utf8.zig",
    "Zigolean/ReleaseFast/Export/tape_helpers.zig",
    "python/src/zigolean_walk_matched.zig",
    # Last: the fused parser's own object must not shift the retained objects.
    "python/src/zigolean_fused_ext.zig",
    # The bounded short-document builder, after the fused parser.
    "python/src/zigolean_tiny_ext.zig",
]

_ARCH = {
    "x86_64": "x86_64",
    "amd64": "x86_64",
}.get(platform.machine(), platform.machine())


def _glibc_target() -> str:
    return os.environ.get("ZIGOLEAN_MANYLINUX_GLIBC", "2.17")


def _python_tag() -> str:
    return f"cp{sys.version_info.major}{sys.version_info.minor}"


def _platform_tag() -> str:
    return f"manylinux_{_glibc_target().replace('.', '_')}_{_ARCH}"


def _wheel_name() -> str:
    tag = _python_tag()
    return f"{DIST}-{VERSION}-{tag}-{tag}-{_platform_tag()}.whl"


def _metadata() -> str:
    return (
        "Metadata-Version: 2.1\n"
        f"Name: {NAME}\n"
        f"Version: {VERSION}\n"
        f"Summary: {SUMMARY}\n"
        f"Requires-Python: {REQUIRES_PYTHON}\n"
        "License: Apache-2.0\n"
    )


def _wheel_metadata() -> str:
    tag = _python_tag()
    return (
        "Wheel-Version: 1.0\n"
        "Generator: zjson-build-backend\n"
        "Root-Is-Purelib: false\n"
        f"Tag: {tag}-{tag}-{_platform_tag()}\n"
    )


def _zigolean_root() -> Path:
    value = os.environ.get("ZIGOLEAN_ROOT")
    if not value:
        raise RuntimeError(
            "ZIGOLEAN_ROOT is required: point it at the pinned zigolean checkout"
        )
    root = Path(value).resolve()
    missing = [rel for rel in SOURCE_RELATIVE if not (root / rel).is_file()]
    if missing:
        raise RuntimeError(
            "ZIGOLEAN_ROOT is not a compatible zigolean checkout; missing: "
            + ", ".join(missing)
        )
    return root


def _check_platform() -> None:
    """The wheel is cp312-cp312 manylinux: release CPython 3.12 on x86-64."""
    soabi = sysconfig.get_config_var("SOABI")
    if (
        sys.version_info[:2] != (3, 12)
        or sys.platform != "linux"
        or _ARCH != "x86_64"
        or sys.abiflags != ""
        or soabi != "cpython-312-x86_64-linux-gnu"
    ):
        raise RuntimeError(
            "zjson 0.1.0 builds only for release CPython 3.12 "
            f"(glibc) on x86-64 Linux, not {sys.version.split()[0]} "
            f"{sys.platform}/{_ARCH} abiflags={sys.abiflags!r} SOABI={soabi!r}"
        )


def _zig_build(out_path: Path, workdir: Path) -> None:
    """Compile each zigolean Zig unit and link the extension.

    Zig 0.17 takes one root source file per invocation, so every unit is an
    object build and the shared library is linked from the objects.
    """
    _check_platform()
    root = _zigolean_root()
    zig = os.environ.get("ZIGOLEAN_ZIG", "zig")
    common = [
        "-O",
        "ReleaseFast",
        "-fPIC",
        "-target",
        f"x86_64-linux-gnu.{_glibc_target()}",
        "-mcpu",
        "baseline",
    ]
    objs = []
    objdir = workdir / "obj"
    objdir.mkdir(parents=True, exist_ok=True)
    for index, source_rel in enumerate(SOURCE_RELATIVE):
        obj = objdir / f"{index}.o"
        subprocess.run(
            [
                zig,
                "build-obj",
                *common,
                f"-femit-bin={obj}",
                str(root / source_rel),
            ],
            cwd=root,
            check=True,
        )
        objs.append(str(obj))
    subprocess.run(
        [
            zig,
            "build-lib",
            "-dynamic",
            "-fstrip",
            "-lc",
            "-fallow-shlib-undefined",
            *common,
            f"-femit-bin={out_path}",
            *objs,
        ],
        cwd=root,
        check=True,
    )


def _extension_path(directory: Path) -> Path:
    suffix = sysconfig.get_config_var("EXT_SUFFIX")
    if not suffix:
        raise RuntimeError("EXT_SUFFIX is unavailable for this interpreter")
    return directory / f"_zigolean_json{suffix}"


def get_requires_for_build_wheel(config_settings=None):
    return []


def prepare_metadata_for_build_wheel(metadata_directory, config_settings=None):
    _check_platform()
    dist_info = Path(metadata_directory) / f"{DIST}-{VERSION}.dist-info"
    dist_info.mkdir(parents=True, exist_ok=True)
    (dist_info / "METADATA").write_text(_metadata(), encoding="utf-8")
    (dist_info / "WHEEL").write_text(_wheel_metadata(), encoding="utf-8")
    return dist_info.name


def _record_line(arcname: str, data: bytes) -> str:
    digest = base64.urlsafe_b64encode(hashlib.sha256(data).digest()).rstrip(b"=")
    return f"{arcname},sha256={digest.decode('ascii')},{len(data)}\n"


def build_wheel(wheel_directory, config_settings=None, metadata_directory=None):
    _zigolean_root()
    _check_platform()
    if not PACKAGE_SOURCE.is_file():
        raise RuntimeError(f"missing package source: {PACKAGE_SOURCE}")

    target = Path(wheel_directory) / _wheel_name()
    target.parent.mkdir(parents=True, exist_ok=True)

    with tempfile.TemporaryDirectory(prefix="zjson-wheel-") as tmp:
        tmp_path = Path(tmp)
        ext = _extension_path(tmp_path)
        _zig_build(ext, tmp_path)
        payload: dict[str, bytes] = {
            f"{DIST}/__init__.py": PACKAGE_SOURCE.read_bytes(),
            f"{DIST}/{ext.name}": ext.read_bytes(),
            f"{DIST}-{VERSION}.dist-info/METADATA": _metadata().encode("utf-8"),
            f"{DIST}-{VERSION}.dist-info/WHEEL": _wheel_metadata().encode("utf-8"),
        }
        record = "".join(_record_line(k, v) for k, v in sorted(payload.items()))
        record += f"{DIST}-{VERSION}.dist-info/RECORD,,\n"
        payload[f"{DIST}-{VERSION}.dist-info/RECORD"] = record.encode("utf-8")

        # Fixed member timestamps make the wheel bytes a function of inputs, so
        # the recorded hash identifies the exact source build.
        with zipfile.ZipFile(target, "w", zipfile.ZIP_DEFLATED) as zf:
            for arcname, data in sorted(payload.items()):
                info = zipfile.ZipInfo(arcname, date_time=(1980, 1, 1, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o644 << 16
                zf.writestr(info, data)
    return target.name
