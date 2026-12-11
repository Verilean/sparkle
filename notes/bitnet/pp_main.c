/* Evaluate the standalone BitNet peripheral C simulation for the 8 golden inputs.
   Build: gcc -O0 -I/tmp/bitnet-pp -DJITC=\"a_jit.c\" notes/bitnet/pp_main.c -o /tmp/bitnet-pp/pp */
#include <stdio.h>
#include JITC
int main(void) {
  const JitVTable *vt = jit_vtable();
  void *c = vt->create();
  unsigned long long in[8] = {0x10000, 0x20000, 0x30000, 0x40000, 0x80000, 0x100, 0x12345678, 0};
  for (int i = 0; i < 8; i++) {
    vt->set_input(c, 0, in[i]);
    vt->eval(c);
    printf("in=%08llx out=%08llx\n", in[i], (unsigned long long)vt->get_output(c, 0));
    if (i == 0)
      for (uint32_t w = 0; w < vt->num_wires(); w++)
        printf("  %-22s %016llx\n", vt->wire_name(w), (unsigned long long)vt->get_wire(c, w));
  }
  return 0;
}
