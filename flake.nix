{
  description = "cctt: Experiments on high-performance evaluation for cubical type theories";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/b1b875982b17dabde9b4a37f3e229e74913e6db3";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs =
    {
      self,
      nixpkgs,
      flake-utils,
    }:
    flake-utils.lib.eachDefaultSystem (
      system:
      let
        pkgs = nixpkgs.legacyPackages.${system};
        hpkgs = pkgs.haskellPackages;
        pkg = hpkgs.callCabal2nix "cctt" ./. { };
      in
      {
        packages.default = pkg;
        devShells.default = hpkgs.shellFor {
          packages = _: [ pkg ];
          nativeBuildInputs = [ hpkgs.cabal-install ];
        };
      }
    );
}
