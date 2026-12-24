{
  # Fit experiments only (Issue sparkle-pqc-fit): a newer place-and-route than the pinned flow in
  # ../nix, for A/B runs on the same netlist. Not the board flow; flake.lock pins the nixpkgs revision.
  description = "Sparkle FPGA tools (newer nextpnr for fit experiments)";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  outputs = { self, nixpkgs }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" ];
      forAll = f: nixpkgs.lib.genAttrs systems (s: f nixpkgs.legacyPackages.${s});
    in {
      devShells = forAll (pkgs: rec {
        fpga = pkgs.mkShell { packages = [ pkgs.yosys pkgs.nextpnr pkgs.python3Packages.apycula pkgs.python3 ]; };
        default = fpga;
      });
    };
}
