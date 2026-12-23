import OMAReductions.R_mo_253403_R1
import Mathlib

-- The parent reduction OMAReductions.R_mo_253403_R1 already proves H2 (its private theorem `cyclic_eigenvector`).
open private cyclic_eigenvector from OMAReductions.R_mo_253403_R1 in
theorem OMA.solution : OMA.R_mo_253403_R1.H2 := cyclic_eigenvector
