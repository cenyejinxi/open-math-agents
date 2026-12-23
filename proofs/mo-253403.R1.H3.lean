import OMAReductions.R_mo_253403_R1
import Mathlib

-- The parent reduction OMAReductions.R_mo_253403_R1 already proves H3 (its private theorem `radical_obstruction`).
open private radical_obstruction from OMAReductions.R_mo_253403_R1 in
theorem OMA.solution : OMA.R_mo_253403_R1.H3 := radical_obstruction
