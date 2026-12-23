import OMAReductions.R_mo_253403_R1
import Mathlib

-- The parent reduction OMAReductions.R_mo_253403_R1 already proves H4 (its private theorem `involution_moves_i`).
open private involution_moves_i from OMAReductions.R_mo_253403_R1 in
theorem OMA.solution : OMA.R_mo_253403_R1.H4 := involution_moves_i
