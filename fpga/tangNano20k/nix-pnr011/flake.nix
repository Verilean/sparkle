{
  # SECOND pinned tool set, only for place and route + bitstream of the full BitNet board top (notes/bitnet-tang20k/integration.md section 4.7).
  # A toolchain change on purpose: yosys / iverilog / openFPGALoader stay those of the pinned flake (nixos-25.11, yosys 0.55: the netlist is the same),
  # nextpnr-himbaechel and apycula (gowin_pack) come from a newer nixpkgs.  The pinned nextpnr-himbaechel 0.9 does not place the board top; 0.11.1 does.
  # nixpkgs-new = nixos-unstable at 23bf3288d87f (provides nextpnr 0.11.1 and apycula 0.35; store paths are those of the original experiment, integration.md 4.7).
  # (The revision first written here, 7dcdd873, provides nextpnr 0.10 / apycula 0.32 - not usable.)  Locked by flake.lock:
  #   nix develop path:fpga/tangNano20k/nix-pnr011 -c scripts/bitnet/pnr_top.sh GEN SCRATCH/pnr 40.5
  # (the shell exports NEXTPNR / GOWIN_PACK, which scripts/bitnet/pnr_top.sh honours).
  description = "Sparkle FPGA tools: pinned yosys, newer nextpnr-himbaechel + apycula";
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-25.11";
  inputs.nixpkgs-new.url = "github:NixOS/nixpkgs/23bf3288d87fd6d46b0f2ef6e7050b770839f5d6";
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
