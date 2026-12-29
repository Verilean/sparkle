{
  # SECOND pinned tool set, only for place and route + bitstream of the full BitNet board top (notes/bitnet-tang20k/integration.md section 4.7).
  # A toolchain change on purpose: yosys / iverilog / openFPGALoader stay those of the pinned flake (nixos-25.11, yosys 0.55: the netlist is the same),
  # nextpnr-himbaechel and apycula (gowin_pack) come from a newer nixpkgs.  The pinned nextpnr-himbaechel 0.9 does not place the board top; 0.11.1 does.
  # The revision below is the nixpkgs of the machine the experiment ran on (NixOS 26.05.20261102); [assumed] it provides nextpnr 0.11.1 and apycula 0.35 -
  # the experiment itself used those store paths directly (integration.md 4.7), because the build machine had no network.
  # NOT locked yet: run `nix flake lock path:fpga/tangNano20k/nix-pnr011` once with network access and commit flake.lock, then
  #   nix develop path:fpga/tangNano20k/nix-pnr011 -c scripts/bitnet/pnr_top.sh GEN SCRATCH/pnr 40.5
  # (the shell exports NEXTPNR / GOWIN_PACK, which scripts/bitnet/pnr_top.sh honours).  Check `nextpnr-himbaechel --version` (0.11.1) and `gowin_pack` (apycula 0.35) before relying on it.
  description = "Sparkle FPGA tools: pinned yosys, newer nextpnr-himbaechel + apycula";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-25.11";
  inputs.nixpkgs-new.url = "github:NixOS/nixpkgs/7dcdd87373d72e7a2173e4db02e20d3d7f495cfd";
  outputs = { self, nixpkgs, nixpkgs-new }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" ];
      forAll = f: nixpkgs.lib.genAttrs systems (s: f nixpkgs.legacyPackages.${s} nixpkgs-new.legacyPackages.${s});
    in {
      devShells = forAll (pkgs: new: rec {
        fpga = pkgs.mkShell {
          packages = [ pkgs.yosys pkgs.python3 pkgs.iverilog pkgs.openfpgaloader ];
          NEXTPNR = "${new.nextpnr}/bin/nextpnr-himbaechel";
          GOWIN_PACK = "${new.python3Packages.apycula}/bin/gowin_pack";
        };
        default = fpga;
      });
    };
}
