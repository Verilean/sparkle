import SparkleProof.Core
import Tools.VedU1Entry

/-!
# SparkleProof.Single — the U1 proof entry

`import SparkleProof.Single` gives `#ved_u1 f` (single module: combinational bodies,
`Signal.loop` registers, a `×`-tree or structure of output signals) together with the
contract and extraction lemmas of `SparkleProof.Core`.  It is the same command as
`import Tools.VedU1Entry`; the old import keeps working unchanged.

This module is a facade: it adds no definitions.  Its build closure is that of
`Tools.VedU1Entry` (the compiler `Sparkle.Compiler.Elab`, the U1 proof tactics), so
"thin" is about the import surface, not about build cost.
-/
