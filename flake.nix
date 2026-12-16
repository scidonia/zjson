{
  description = "zjson: a Zig JSON parser and serializer built to the zigolean specification";

  inputs = {
    # The nixpkgs revision pinned by zigolean (Lean 4.35.0 / Zig 0.17.1).
    nixpkgs.url = "github:NixOS/nixpkgs/e713fda5ec9fad59317d86214b1ee646a11896ea";

    # zigolean is the library/specification/proof dependency.
    # Its source tree supplies the Zig units compiled into the wheel and the
    # Lean project used by scripts/check-lean.sh.
    zigolean = {
      url = "github:scidonia/zigolean/6d160a4b7d88f7dee2c90ca2b234519d1e7bf158";
      flake = false;
    };
  };

  outputs = { self, nixpkgs, zigolean }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      python = pkgs.python312;

      wheel = pkgs.stdenv.mkDerivation {
        pname = "zjson";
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
        ];
        shellHook = ''
          export ZIGOLEAN_ROOT="${zigolean}"
          export ZIGOLEAN_ZIG="${pkgs.zig}/bin/zig"
          echo "zjson shell: ZIGOLEAN_ROOT=$ZIGOLEAN_ROOT"
          echo "build wheel: scripts/build-wheel.sh"
          echo "lean check:  scripts/check-lean.sh"
        '';
      };
    };
}
