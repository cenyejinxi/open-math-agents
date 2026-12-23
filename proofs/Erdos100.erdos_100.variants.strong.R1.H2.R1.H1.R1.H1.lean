import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

section

open private ncard_distances_le_diam line_diam from OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1.H1 :=
  ⟨ncard_distances_le_diam, fun A h => line_diam A h⟩

end
