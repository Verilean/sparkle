{
  # Pinned tools for the Tang Nano 20K flow (fpga/tangNano20k): synthesis, place and route,
  # bitstream packing and flashing.  `nix develop path:fpga/tangNano20k/nix` (a path flake, so only this directory is copied).
  description = "Sparkle FPGA tools";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-25.11";
  outputs = { self, nixpkgs }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" ];
      forAll = f: nixpkgs.lib.genAttrs systems (s: f nixpkgs.legacyPackages.${s});
    in {
      devShells = forAll (pkgs: rec {
        fpga = pkgs.mkShell {
          packages = [ pkgs.yosys pkgs.nextpnr pkgs.python3Packages.apycula pkgs.openfpgaloader pkgs.python3 pkgs.iverilog ];
        };
        default = fpga;
      });
    };
}
