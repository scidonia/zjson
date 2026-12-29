{
  description = "zjson: a Zig JSON parser and serializer built to the zigolean specification";

  inputs = {
    # The nixpkgs revision pinned by zigolean (Lean 4.35.0 / Zig 0.17.1).
    nixpkgs.url = "github:NixOS/nixpkgs/e713fda5ec9fad59317d86214b1ee646a11896ea";

    # zigolean is the executable implementation library.  Its source tree
    # supplies the Zig units compiled into the wheel; it is not a proof
    # dependency.
    zigolean = {
      url = "github:scidonia/zigolean/0092d2110362f4f168e01266a33868613e96b864";
      flake = false;
    };

    # Lean proof tooling and the pinned Lake dependency closure.
    leanllvm = {
      url = "github:scidonia/lean-llvm/dcfcb07491d200cde9179b59e044a0f49a3db722";
      flake = false;
    };
    mathlib = {
      url = "github:leanprover-community/mathlib4/56a005855ea17e0b0958f73ec801ae140b0a1679";
      flake = false;
    };
    plausible = {
      url = "github:leanprover-community/plausible/dfa4f38190d07c37e315953e08b90fe2d95b3c24";
      flake = false;
    };
    LeanSearchClient = {
      url = "github:leanprover-community/LeanSearchClient/d6b4c7be5be75ec4917c873ac50c756dc1436372";
      flake = false;
    };
    importGraph = {
      url = "github:leanprover-community/import-graph/a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93";
      flake = false;
    };
    proofwidgets = {
      url = "github:leanprover-community/ProofWidgets4/df72b022e558978a1c50264cfc4d7fec86fa8e04";
      flake = false;
    };
    aesop = {
      url = "github:leanprover-community/aesop/4a174c490d8707121c4a9290800489f105d85e07";
      flake = false;
    };
    Qq = {
      url = "github:leanprover-community/quote4/dce0ad79c486cb1fb504af04f953c3466b0c6db8";
      flake = false;
    };
    batteries = {
      url = "github:leanprover-community/batteries/66e469188fe07963e5cf666c7d4433f45b8131c5";
      flake = false;
    };
    Cli = {
      url = "github:leanprover/lean4-cli/c24fe6078c630e89b489bffe59b3e20ac30d12c8";
      flake = false;
    };
  };

  outputs = { self, nixpkgs, zigolean, leanllvm, mathlib, plausible
            , LeanSearchClient, importGraph, proofwidgets, aesop, Qq
            , batteries, Cli }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      python = pkgs.python312;

      zigoleanRev = "0092d2110362f4f168e01266a33868613e96b864";
      leanllvmRev = "dcfcb07491d200cde9179b59e044a0f49a3db722";
      mathlibRev = "56a005855ea17e0b0958f73ec801ae140b0a1679";

      # LeanLLVM dcfcb07 committed two Emacs artifacts: `LeanLLVM/.#Semantics.lean`
      # is a dangling symlink and `LeanLLVM/#Semantics.lean#` is an autosave file.
      # Lake's manifest v1.3.0 path copy (copyDirAll) fails on the dangling
      # symlink, so the tree Lake sees is a cleaned copy of the pinned source.
      leanllvmSrc = pkgs.runCommand "leanllvm-${leanllvmRev}-src" { } ''
        mkdir -p $out
        cp -a ${leanllvm}/. $out/
        chmod -R u+w $out
        find $out \( -name '.#*' -o -name '#*#' \) -print -delete
      '';

      # Package name -> source tree. The order is the manifest order of
      # lake-manifest.json: LeanLLVM first, then mathlib and mathlib's requires.
      sourceOf = {
        LeanLLVM = leanllvmSrc;
        mathlib = mathlib;
        plausible = plausible;
        LeanSearchClient = LeanSearchClient;
        importGraph = importGraph;
        proofwidgets = proofwidgets;
        aesop = aesop;
        Qq = Qq;
        batteries = batteries;
        Cli = Cli;
      };
      packageNames = [
        "LeanLLVM"
        "mathlib"
        "plausible"
        "LeanSearchClient"
        "importGraph"
        "proofwidgets"
        "aesop"
        "Qq"
        "batteries"
        "Cli"
      ];

      # Lake --packages override. `copy: true` makes Lake copy each source into
      # `.lake/packages/<name>`; without it Lake writes into the read-only store
      # package dir. `schemaVersion` 1.3.0 selects the current entry parser.
      lakePackages = pkgs.writeText "lake-packages.json" (builtins.toJSON {
        schemaVersion = "1.3.0";
        packages = map (name: {
          inherit name;
          type = "path";
          dir = builtins.toString sourceOf.${name};
          inherited = false;
          copy = true;
        }) packageNames;
      });

      # `lake update` ignores --packages and clones; the manifest is committed
      # and every build resolves from the pinned sources. The wrapper also
      # refuses `upgrade`, which rewrites the manifest the same way.
      lakeWrapped = pkgs.writeShellScriptBin "lake" ''
        for arg in "$@"; do
          case "$arg" in
            update | upgrade)
              echo "lake: refusing '$arg': lake-manifest.json is committed and builds resolve from pinned sources" >&2
              exit 2
              ;;
          esac
        done
        # Lake accepts --version and --help only as its first argument, so the
        # --packages override must not precede them.
        case "''${1:-}" in
          --version | --help | -h) exec ${pkgs.lean4}/bin/lake "$@" ;;
        esac
        export GIT_TERMINAL_PROMPT=0
        exec ${pkgs.lean4}/bin/lake --packages=${lakePackages} "$@"
      '';

      wheel = pkgs.stdenv.mkDerivation {
        pname = "scidonia-zjson";
        version = "0.1.0";
        src = self;

        nativeBuildInputs = [ python pkgs.zig ];

        buildPhase = ''
          runHook preBuild
          export ZIGOLEAN_ROOT=${zigolean}
          export ZIGOLEAN_ZIG=${pkgs.zig}/bin/zig
          ${python}/bin/python3.12 -c 'import sys; sys.path.insert(0, "python"); import zjson_build_backend as b; print(b.build_wheel("dist"))'
          runHook postBuild
        '';

        installPhase = ''
          runHook preInstall
          mkdir -p "$out"
          cp dist/*.whl "$out/"
          runHook postInstall
        '';
      };
    in {
      packages.${system} = {
        inherit wheel;
        default = wheel;
      };

      pins = {
        zigoleanRev = zigoleanRev;
        leanVersion = pkgs.lean4.version;
        zigVersion = pkgs.zig.version;
        leanllvmRev = leanllvmRev;
        leanllvmSrc = builtins.toString leanllvmSrc;
        mathlibRev = mathlibRev;
        mathlibSrc = builtins.toString mathlib;
        lakePackages = builtins.toString lakePackages;
      };

      devShells.${system}.default = pkgs.mkShell {
        name = "zjson";
        packages = [
          python
          pkgs.python312Packages.pip
          pkgs.zig
          pkgs.git
          pkgs.jq
          pkgs.file
          pkgs.binutils
          pkgs.lean4
          pkgs.coreutils
        ];
        shellHook = ''
          unset -f lake lean 2>/dev/null || true
          export PATH=${lakeWrapped}/bin:$PATH
          export ZIGOLEAN_LAKE_PACKAGES=${lakePackages}
          export ZIGOLEAN_LEANLLVM_SRC=${leanllvmSrc}
          export ZIGOLEAN_MATHLIB_SRC=${mathlib}
          export ZIGOLEAN_ROOT="${zigolean}"
          export ZIGOLEAN_ZIG="${pkgs.zig}/bin/zig"
          echo "zjson shell: ZIGOLEAN_ROOT=$ZIGOLEAN_ROOT"
          echo "build wheel: scripts/build-wheel.sh"
          echo "lean check:  scripts/check-lean.sh"
        '';
      };
    };
}
