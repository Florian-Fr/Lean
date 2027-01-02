import SphericalRips.RipsAttachConc

/-!
# The split-weight bundle retracts onto the unsplit laws

Manuscript, Lemma `lem:attach`, in the non-merging law spaces `B'_N`. The splitting concentration
(`SphericalRips.Attach.concW`) runs on the split-weight disk bundle `D_N`:

* `concLaw : I × D_N → D_N`, continuous (`continuous_concLaw`; continuity on the finite closed
  cover by the choices of maximal labels, `isClosed_concSet`), starting at the identity
  (`concLaw_zero`), ending at `unsplit ∘ merge` (`concLaw_one`), and preserving the merged law
  (`merge_concLaw`), hence the boundary `S_N`.
* `dEquiv hN D : D_N ≃ₕ SO(m) ×_{G⁺_X} P(X)` and `sEquiv hN D : S_N ≃ₕ SO(m) ×_{G⁺_X} ∂P(X)`,
  both with `toFun = merge` (`dEquiv_apply`, `sEquiv_apply`) and inverse `unsplit`.
-/

noncomputable section

open Finset Topology unitInterval
open scoped RealInnerProductSpace

namespace SphericalRips.Attach

open SphericalRips.AttHom SphericalRips.Law

variable {m N : ℕ} {α : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu m}

/-! ## Distinct points of `X` are separated -/

omit [DecidableEq ι] in
theorem fx_ne_iff (hX : Function.Injective X) (z : Fib X N α) (i j : Fin N) :
    fx z i ≠ fx z j ↔ sepX hX ≤ dist (fx z i) (fx z j) := by
  constructor
  · intro h
    rw [← X_idxX z i, ← X_idxX z j] at h ⊢
    exact sepX_le hX fun h' => h (by rw [h'])
  · intro h h'
    rw [h', dist_self] at h
    exact absurd h (not_le.mpr (sepX_pos hX))

/-! ## The closed cover by the choices of maximal labels -/

/-- The pairs on which `χ` is a valid choice of maximal labels. -/
def concSet (X : ι → Eu m) (N : ℕ) (α : ℝ) (χ : Fin N → Fin N) :
    Set (I × (SOg m × Fib X N α)) :=
  {q | ConcValid χ (fx q.2.2) (fp q.2.2)}

omit [DecidableEq ι] in
theorem isClosed_concSet (hX : Function.Injective X) (χ : Fin N → Fin N) :
    IsClosed (concSet X N α χ) := by
  have hx : ∀ j, Continuous fun q : I × (SOg m × Fib X N α) => fx q.2.2 j :=
    fun j => (continuous_apply j).comp (continuous_fx.comp (continuous_snd.comp continuous_snd))
  have hp : ∀ j, Continuous fun q : I × (SOg m × Fib X N α) => fp q.2.2 j :=
    fun j => (continuous_apply j).comp (continuous_fp.comp (continuous_snd.comp continuous_snd))
  have e : concSet X N α χ = ⋂ j, ({q : I × (SOg m × Fib X N α) | fx q.2.2 (χ j) = fx q.2.2 j} ∩
      {q | fp q.2.2 j ≤ fp q.2.2 (χ j)} ∩
      ⋂ j', {q : I × (SOg m × Fib X N α) | fx q.2.2 j' = fx q.2.2 j → χ j' = χ j}) := by
    ext q; simp [concSet, ConcValid, and_assoc]
  rw [e]
  refine isClosed_iInter fun j => ((isClosed_eq (hx _) (hx _)).inter
    (isClosed_le (hp _) (hp _))).inter (isClosed_iInter fun j' => ?_)
  by_cases h : χ j' = χ j
  · simp only [h, imp_true_iff, Set.ofPred_true]; exact isClosed_univ
  · have e2 : {q : I × (SOg m × Fib X N α) | fx q.2.2 j' = fx q.2.2 j → χ j' = χ j} =
        {q | sepX hX ≤ dist (fx q.2.2 j') (fx q.2.2 j)} := by
      ext q
      simp only [h, imp_false, Set.mem_ofPred_eq]
      exact fx_ne_iff hX q.2.2 j' j
    rw [e2]
    exact isClosed_le continuous_const ((hx j').dist (hx j))

/-! ## The concentration on `D_N` -/

/-- The concentrated fibre point. -/
def concFib (χ : Fin N → Fin N) (s : I) (z : Fib X N α) (hv : ConcValid χ (fx z) (fp z)) :
    Fib X N α :=
  ⟨⟨(fx z, concW χ s (fx z) (fp z)), z.1.2.1, trivial,
    concW_isBal hv (fp_isBal z) s.2.1 s.2.2⟩, z.2⟩

/-- The concentration on a piece of the cover. -/
def concPt (χ : Fin N → Fin N) (q : concSet X N α χ) : SOg m × Fib X N α :=
  (q.1.2.1, concFib χ q.1.1 q.1.2.2 q.2)

omit [DecidableEq ι] in
theorem continuous_concPt (hX : Function.Injective X) (χ : Fin N → Fin N) :
    Continuous (concPt (X := X) (N := N) (α := α) χ) := by
  have hq : Continuous fun q : concSet X N α χ => (q : I × (SOg m × Fib X N α)) :=
    continuous_subtype_val
  refine (continuous_fst.comp (continuous_snd.comp hq)).prodMk ?_
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  have hz : Continuous fun q : concSet X N α χ => q.1.2.2 := continuous_snd.comp
    (continuous_snd.comp hq)
  have hs : Continuous fun q : concSet X N α χ => (q.1.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp hq)
  refine (continuous_fx.comp hz).prodMk (continuous_pi fun j => ?_)
  change Continuous fun q : concSet X N α χ =>
    (1 - (q.1.1 : ℝ)) * fp q.1.2.2 j + if χ j = j then (q.1.1 : ℝ) * lmass q.1.2.2 j else 0
  refine ((continuous_const.sub hs).mul ((continuous_apply j).comp (continuous_fp.comp hz))).add ?_
  split_ifs
  · exact hs.mul ((continuous_lmass hX j).comp hz)
  · exact continuous_const

/-- A valid choice of maximal labels. -/
def concChoice (z : Fib X N α) : Fin N → Fin N := (exists_concValid (fx z) (fp z)).choose

omit [Fintype ι] [DecidableEq ι] in
theorem concChoice_spec (z : Fib X N α) : ConcValid (concChoice z) (fx z) (fp z) :=
  (exists_concValid (fx z) (fp z)).choose_spec

/-- The concentration on `I × (SO(m) × F_N)`, with a chosen choice of maximal labels. -/
def concFun (q : I × (SOg m × Fib X N α)) : DN X N α :=
  dMk (concPt (concChoice q.2.2) ⟨q, concChoice_spec q.2.2⟩)

omit [Fintype ι] [DecidableEq ι] in
/-- The keys of concentrations of pairs with the same key agree. -/
theorem dKey_conc {g g' : SOg m} {z z' : Fib X N α}
    (h : dKey X (g, z) = dKey X (g', z')) {χ ψ : Fin N → Fin N}
    (hχ : ConcValid χ (fx z) (fp z)) (hψ : ConcValid ψ (fx z') (fp z')) (s : I) :
    dKey X (g, concFib χ s z hχ) = dKey X (g', concFib ψ s z' hψ) := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  refine Prod.ext h1 ?_
  change lawKey (fun i => rot m g (fx z i), concW χ s (fx z) (fp z)) =
    lawKey (fun i => rot m g' (fx z' i), concW ψ s (fx z') (fp z'))
  have e1 := concW_rot g χ s (fx z) (fp z)
  have e2 := concW_rot g' ψ s (fx z') (fp z')
  rw [← e1, ← e2]
  exact lawKey_conc (fp_nonneg z) (fp_nonneg z') h2 (hχ.rotate g) (hψ.rotate g') s

omit [Fintype ι] [DecidableEq ι] in
theorem concFun_eq (χ : Fin N → Fin N) (q : concSet X N α χ) : concFun q.1 = dMk (concPt χ q) :=
  dMk_eq_iff.mpr (dKey_conc rfl _ _ _)

omit [DecidableEq ι] in
theorem continuous_concFun (hX : Function.Injective X) :
    Continuous (concFun : I × (SOg m × Fib X N α) → DN X N α) := by
  refine LocallyFinite.continuous (f := fun χ : Fin N → Fin N => concSet X N α χ)
    (locallyFinite_of_finite _) ?_ (fun χ => isClosed_concSet hX χ) fun χ => ?_
  · refine Set.eq_univ_of_forall fun q => Set.mem_iUnion.mpr ?_
    exact ⟨_, concChoice_spec q.2.2⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (concSet X N α χ).domRestrict concFun = fun q => dMk (concPt χ q) :=
      funext fun q => concFun_eq χ q
    rw [this]
    exact continuous_dMk.comp (continuous_concPt hX χ)

/-- **The concentration on `I × D_N`.** -/
def concLaw (q : I × DN X N α) : DN X N α :=
  Quotient.liftOn q.2 (fun r => concFun (q.1, r)) fun r r' h => dMk_eq_iff.mpr
    (dKey_conc h (concChoice_spec r.2) (concChoice_spec r'.2) q.1)

omit [DecidableEq ι] in
theorem continuous_concLaw (hX : Function.Injective X) :
    Continuous (concLaw : I × DN X N α → DN X N α) :=
  isQuotientMap_dMk.continuous_lift_prod_right (continuous_concFun hX)

omit [Fintype ι] [DecidableEq ι] in
theorem concLaw_dMk (s : I) (q : SOg m × Fib X N α) :
    concLaw (s, dMk q) = dMk (q.1, concFib (concChoice q.2) s q.2 (concChoice_spec q.2)) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem concLaw_zero (d : DN X N α) : concLaw (0, d) = d := by
  induction d using DN.ind with
  | h q =>
    rw [concLaw_dMk]
    congr 2
    apply Subtype.ext; apply Subtype.ext
    change (fx q.2, concW _ 0 (fx q.2) (fp q.2)) = _
    rw [concW_zero]

variable (D : AttData m α X)

omit [Fintype ι] [DecidableEq ι] in
theorem wt_concFib (χ : Fin N → Fin N) (s : I) (z : Fib X N α)
    (hv : ConcValid χ (fx z) (fp z)) : wt (concFib χ s z hv) = wt z := by
  funext e
  exact mass_concW hv s (X e)

/-- **The concentration preserves the merged law.** -/
theorem merge_concLaw (q : I × DN X N α) : merge D (concLaw q) = merge D q.2 := by
  obtain ⟨s, d⟩ := q
  induction d using DN.ind with
  | h q =>
    rw [concLaw_dMk, merge_dMk, merge_dMk]
    congr 1
    refine Prod.ext rfl (Subtype.ext (Subtype.ext ?_))
    change wt (concFib _ s q.2 (concChoice_spec q.2)) - ctr D.inj = wt q.2 - ctr D.inj
    rw [wt_concFib]

variable (hN : Fintype.card ι ≤ N)

/-- **At time one the concentration is `unsplit ∘ merge`.** -/
theorem concLaw_one (d : DN X N α) : concLaw (1, d) = unsplit hN D (merge D d) := by
  induction d using DN.ind with
  | h q =>
    obtain ⟨g, z⟩ := q
    rw [concLaw_dMk, merge_dMk, unsplit_attMk, dMk_eq_iff]
    refine Prod.ext rfl ?_
    refine lawKey_eq_of_lawFun_eq fun f => ?_
    have hu := sum_unsplitTot hN D g ((g, mergeDisk D z) : SOg m × Disk (pGauge D.inj)) f
    have hv : uVec D ((g, mergeDisk D z) : SOg m × Disk (pGauge D.inj)) = wt z := by
      change ctr D.inj + (wt z - ctr D.inj) = wt z
      abel
    rw [hv] at hu
    change ∑ i, concW (concChoice z) (1 : I) (fx z) (fp z) i *
      f (rot m g (fx z i), concW (concChoice z) (1 : I) (fx z) (fp z) i) = _
    refine Eq.trans ?_ hu.symm
    have hχ := concChoice_spec z
    have h1 : ∀ i, concW (concChoice z) ((1 : I) : ℝ) (fx z) (fp z) i *
        f (rot m g (fx z i), concW (concChoice z) ((1 : I) : ℝ) (fx z) (fp z) i) =
        if concChoice z i = i then mass (fx z) (fp z) (fx z i) *
          f (rot m g (fx z i), mass (fx z) (fp z) (fx z i)) else 0 := by
      intro i; simp only [concW, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
      split_ifs <;> simp
    simp only [h1]
    rw [← sum_filter]
    have h2 := sum_reps hχ (fun v => f (rot m g v, mass (fx z) (fp z) v))
    simp only [smul_eq_mul] at h2
    change ∑ i ∈ reps (concChoice z), _ = _
    rw [h2]
    have h3 := sum_regroup D.inj z (fun v => f (rot m g v, mass (fx z) (fp z) v))
    simp only [smul_eq_mul] at h3
    rw [h3]
    rfl

/-- **The splitting concentration** `id ≃ unsplit ∘ merge` on `D_N`. -/
def concHomotopy :
    ContinuousMap.Homotopy (ContinuousMap.id (DN X N α)) ((unsplit hN D).comp (merge D)) where
  toFun := concLaw
  continuous_toFun := continuous_concLaw D.inj
  map_zero_left d := concLaw_zero d
  map_one_left d := concLaw_one D hN d

/-- **`D_N ≃ₕ SO(m) ×_{G⁺_X} P(X)`**, by the merge map. -/
def dEquiv : ContinuousMap.HomotopyEquiv (DN X N α) (DStar D.inj) where
  toFun := merge D
  invFun := unsplit hN D
  left_inv := ⟨(concHomotopy D hN).symm⟩
  right_inv := by
    have : (merge D).comp (unsplit hN D) = ContinuousMap.id (DStar D.inj) :=
      ContinuousMap.ext fun y => merge_unsplit hN D y
    rw [this]

theorem dEquiv_apply (d : DN X N α) : dEquiv D hN d = merge D d := rfl

/-- The merge map on the boundaries. -/
def mergeS : C(SN D N, SStar D.inj) :=
  ⟨fun d => ⟨merge D d.1, d.2⟩, ((merge D).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The unsplit map on the boundaries. -/
def unsplitS : C(SStar D.inj, SN D N) :=
  ⟨fun y => ⟨unsplit hN D y.1, unsplit_mem_SN D hN y.2⟩,
    ((unsplit hN D).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem concLaw_mem_SN (q : I × SN D N) : concLaw (q.1, q.2.1) ∈ SN D N := by
  change merge D (concLaw (q.1, q.2.1)) ∈ SStar D.inj
  rw [merge_concLaw]; exact q.2.2

/-- The concentration on the boundary `S_N`. -/
def concHomotopyS : ContinuousMap.Homotopy (ContinuousMap.id (SN D N))
    ((unsplitS D hN).comp (mergeS D)) where
  toFun q := ⟨concLaw (q.1, q.2.1), concLaw_mem_SN D q⟩
  continuous_toFun := ((continuous_concLaw D.inj).comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left d := Subtype.ext (concLaw_zero d.1)
  map_one_left d := Subtype.ext (concLaw_one D hN d.1)

/-- **`S_N ≃ₕ SO(m) ×_{G⁺_X} ∂P(X)`**, by the merge map. -/
def sEquiv : ContinuousMap.HomotopyEquiv (SN D N) (SStar D.inj) where
  toFun := mergeS D
  invFun := unsplitS D hN
  left_inv := ⟨(concHomotopyS D hN).symm⟩
  right_inv := by
    have : (mergeS D).comp (unsplitS D hN) = ContinuousMap.id (SStar D.inj) :=
      ContinuousMap.ext fun y => Subtype.ext (merge_unsplit hN D y.1)
    rw [this]

theorem sEquiv_apply (d : SN D N) : ((sEquiv D hN d : SStar D.inj) : DStar D.inj) = merge D d.1 :=
  rfl

end SphericalRips.Attach
