module

public import VizingDet

/-!
# The solution of the comparator challenge

`VizingDet/Comparator/Challenge.lean` states one theorem without proof, over copies of the
definitions it uses. The library proves it over its own definitions, under the same name:

* `VizingDet.theorem_1_1` (Theorem 1.1) in `VizingDet/Final/Assembly.lean`.

This file imports the library, so its environment holds the theorem. Comparator checks that it has
the type of the challenge and that every definition it uses is the same as in the challenge.
`VizingDet/Checks/Axioms.lean` checks that every declaration in `VizingDet` uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.
-/
