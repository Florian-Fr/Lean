module

public import TopComb.DiffCochain.Assembly
public import TopComb.Obstruction.Homotopy

@[expose] public section

/-!
# `DifferenceCochainStatement` is a theorem

`eqHomApprox`: the generic PL approximation `exists_genericApprox` (`Obstruction/Homotopy.lean`),
with the regularity lemmas `isRegZ_G0`, `isRegZ_G1`, `isRegZ_Gt` (`Obstruction/Regular.lean`),
gives `EqHomApprox m d`. With `differenceCochainInput_of_eqHomApprox` this proves
`DifferenceCochainStatement r d` (tom Dieck II.3.14, crossing form): `exists_difference_cochain`.
-/

noncomputable section

namespace TopComb

namespace DiffCochain

open Obstruction

/-- **Generic PL approximation of an equivariant homotopy**, from `exists_genericApprox`. -/
theorem eqHomApprox (m d : ℕ) : EqHomApprox m d := by
  intro N K dd L hcont hequiv ε hε
  obtain ⟨q, hq, Z, hgen, hclose⟩ :=
    exists_genericApprox (K := K) (dd := dd) hcont (fun π t _ y _ => hequiv π t y) hε
  refine ⟨fun t y => Hint q (symL Z) t y, continuous_Hint q (symL Z),
    fun π t y => Hint_tupAct q π (actE π) (fun c => symL_lact Z π c) t y, hclose,
    fun μ hμ hE => isRegZ_G0 hq hgen hμ hE, fun μ hμ hE => isRegZ_G1 hq hgen hμ hE,
    fun τ hτ hk => isRegZ_Gt hq hgen hτ hk⟩

end DiffCochain

/-- **Difference cochains, crossing form** (tom Dieck, *Transformation Groups*, Lem. II.3.14, with
[MW14, Lem. 41(b)]): `DifferenceCochainStatement r d` holds. -/
theorem exists_difference_cochain (r d : ℕ) : DifferenceCochainStatement r d :=
  DiffCochain.differenceCochainInput_of_eqHomApprox r d (DiffCochain.eqHomApprox (r - 1) d)

@[deprecated (since := "2026-12-13")] alias differenceCochainInput := exists_difference_cochain

end TopComb

end
