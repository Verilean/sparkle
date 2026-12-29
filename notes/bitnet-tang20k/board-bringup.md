# BitNet on Tang Nano 20K: board bring-up and acceptance path

Status: **no board has been connected or written.** This note fixes what the board demo must show and what is needed from the
person at the board before the first write. Nothing here is a claim that the board run works.

## Acceptance path for "text generated on the board"
1. Fixed versions: model image (sha256 recorded in `generate.md`), tokenizer (pinned `tokenizer.json`), bitstream (sha256 recorded
   when built).
2. The Mac loads the model image into the board's SDRAM over the UART (a LOAD frame sequence), then confirms the transfer: total
   length and a checksum computed by the FPGA over the SDRAM contents (and a readback of chosen ranges). A simulation preload of
   the SDRAM does **not** count for the board demo.
3. The Mac sends a fixed prompt (token ids).
4. The FPGA runs all layers, final logits and token selection; the Mac only tokenizes, sends and receives bytes, and decodes the
   returned ids. The Mac does no model arithmetic; comparison with the reference is a separate run (`real_golden.py`).
5. The decoded text and the returned ids are compared with the reference output of the same prompt.

Required pieces that do not exist yet (tracked in the integration PR): fit on GW2AR-18, SDRAM pin constraints, SDRAM clock and
timing values for the real clock, the LOAD / checksum frames in the board link, and their RTL test. `pc_host.py --port` (serial
transport, standard library) exists.

## What is needed from the person at the board (before any write)
1. Board: Tang Nano 20K (GW2AR-LV18QN88C8/I7), connected by USB-C to the Mac. Nothing else attached to its pins.
2. On the Mac:
   ```sh
   brew install openfpgaloader           # programmer
   openFPGALoader --detect               # paste the output: it should name the GW2AR-18 device
   ls /dev/cu.usbserial-*                # paste the output: the board usually shows two ports (JTAG and UART)
   python3 --version                     # the host scripts use the standard library only (the tokenizer needs `tokenizers`)
   ```
3. Decide the first write target: volatile SRAM (`openFPGALoader -b tangnano20k FILE.fs`, lost on power-off; recommended first) or
   flash (`openFPGALoader -b tangnano20k -f FILE.fs`).
4. Confirm the target before each write. No write is made without that confirmation.

## Run on the board (once the pieces above exist)
```sh
openFPGALoader -b tangnano20k bitnet_top.fs                                   # after confirmation only
python3 pc_host.py --port /dev/cu.usbserial-XXXX --ids 5 17 33 --max-new 6     # link check with raw ids
python3 pc_host.py --port /dev/cu.usbserial-XXXX --tok tokenizer.json --prompt "Once upon a time" --max-new 16
```
The UART port is one of the two `cu.usbserial` devices; the other is the programmer. If a run times out, try the other one.
