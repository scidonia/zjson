"""zjson: a Zig JSON parser and serializer built to the zigolean specification.

The implementation is compiled from the pinned zigolean source tree into the
private extension module ``zjson._zigolean_json``.  This package re-exports the
public API.
"""

from ._zigolean_json import (
    DecodeError,
    OPT_APPEND_NEWLINE,
    OPT_INDENT_2,
    OPT_NON_STR_KEYS,
    OPT_SORT_KEYS,
    OPT_STRICT_INTEGER,
    dumps,
    loads,
)

__all__ = [
    "DecodeError",
    "OPT_APPEND_NEWLINE",
    "OPT_INDENT_2",
    "OPT_NON_STR_KEYS",
    "OPT_SORT_KEYS",
    "OPT_STRICT_INTEGER",
    "dumps",
    "loads",
]
