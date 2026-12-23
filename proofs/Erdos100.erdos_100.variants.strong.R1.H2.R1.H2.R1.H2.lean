import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of Erdos100.erdos_100.variants.strong.R1.H2.R1.H2.R1.H2:
a collinear subset L of A with at least (1 - ε) * n + 1 points forces Metric.diam A ≥ (1 - ε) * n.
-/

-- Credit: @bigdegenenergy

section

open private line_diam from OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1.H2 := by
  intro ε _
  filter_upwards with n A _ hsep ⟨L, hLA, hLne, hLcol, hLcard⟩
  have := line_diam L (fun _ _ _ _ a b c d => hsep _ _ _ _ (hLA a) (hLA b) (hLA c) (hLA d)) hLcol hLne
  have := Metric.diam_mono (Finset.coe_subset.mpr hLA) A.finite_toSet.isBounded
  linarith

end
