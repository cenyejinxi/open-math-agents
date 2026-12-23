import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

section

open private ncard_distances_le_diam from OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1.H1 := by
  intro ε _
  filter_upwards with n A _ hsep hge
  exact le_trans hge (ncard_distances_le_diam A hsep)

end
