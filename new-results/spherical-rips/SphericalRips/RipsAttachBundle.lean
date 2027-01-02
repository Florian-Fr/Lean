import SphericalRips.RipsAttachFibre

/-!
# The split-weight disk bundle `D_N = SO(m) ×_{G⁺_X} F_N`

Manuscript, Lemma `lem:attach`, in the non-merging law spaces `B'_N`. For a configuration `X` with
the data `AttData m α X` (injective, unit, pair bound `-α`, a positive dependence with full
support):

* `DN X N α = (SO(m) × F_N)/~`, where `(g, z) ~ (g', z')` iff `g G⁺_X = g' G⁺_X` and the rotated
  laws `g z`, `g' z'` have the same key (`dMk_eq_iff`); this is `SO(m) ×_{G⁺_X} (F_N / keys)`,
  whose points are the pairs (copy of `X`, law of `B'_N` supported in that copy);
* `lawD : D_N → B'_N(t)`, `[g, z] ↦ g z`;
* `merge : D_N → D = SO(m) ×_{G⁺_X} P(X)`, `[g, z] ↦ [g, wt z - ctr]`;
* `unsplit : D → D_N` (one label per point of `X`, the remaining labels of weight zero), with
  `merge ∘ unsplit = id` (`merge_unsplit`);
* `SN = merge⁻¹ S`, the laws missing a point of their copy (`dMk_mem_SN_iff`: some merged weight
  vanishes), closed (`isClosed_SN`).
-/

noncomputable section

open Finset Topology
open scoped RealInnerProductSpace

namespace SphericalRips.Attach

open SphericalRips.AttHom SphericalRips.Law

/-- The standing hypotheses on an attached configuration `X` at pair bound `-α`: injective, unit
vectors with pair bound `-α` (`0 ≤ α`), and a balancing vector with full support. -/
structure AttData (m : ℕ) (α : ℝ) {ι : Type} [Fintype ι] (X : ι → Eu m) : Prop where
  inj : Function.Injective X
  unit : IsUnit X
  pair : PairBound X α
  nonneg : 0 ≤ α
  intPt : HasIntPt X

variable {m N : ℕ} {α : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu m}

/-! ## The space `D_N` -/

section DN

/-- The key of a pair (rotation, fibre point): the coset and the key of the rotated law. -/
def dKey (X : ι → Eu m) (q : SOg m × Fib X N α) : (SOg m ⧸ attGrp X) × Multiset (Eu m × ℝ) :=
  ((q.1 : SOg m ⧸ attGrp X), lawKey (fun i => rot m q.1 (fx q.2 i), fp q.2))

/-- The identification of `SO(m) × F_N` defining `D_N`. -/
def dSetoid (X : ι → Eu m) (N : ℕ) (α : ℝ) : Setoid (SOg m × Fib X N α) := Setoid.ker (dKey X)

/-- **The split-weight disk bundle `D_N = SO(m) ×_{G⁺_X} F_N`.** -/
def DN (X : ι → Eu m) (N : ℕ) (α : ℝ) : Type := Quotient (dSetoid X N α)

instance : TopologicalSpace (DN X N α) := by unfold DN; infer_instance

/-- The class of a pair in `D_N`. -/
def dMk : SOg m × Fib X N α → DN X N α := Quotient.mk _

omit [Fintype ι] [DecidableEq ι] in
theorem dMk_eq_iff {q q' : SOg m × Fib X N α} : dMk q = dMk q' ↔ dKey X q = dKey X q' :=
  Quotient.eq

omit [Fintype ι] [DecidableEq ι] in
theorem isQuotientMap_dMk : IsQuotientMap (dMk : SOg m × Fib X N α → DN X N α) :=
  isQuotientMap_quotient_mk'

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_dMk : Continuous (dMk : SOg m × Fib X N α → DN X N α) :=
  isQuotientMap_dMk.continuous

omit [Fintype ι] [DecidableEq ι] in
theorem dMk_surjective : Function.Surjective (dMk : SOg m × Fib X N α → DN X N α) :=
  Quotient.mk_surjective

omit [Fintype ι] [DecidableEq ι] in
theorem DN.ind {P : DN X N α → Prop} (h : ∀ q, P (dMk q)) (d : DN X N α) : P d :=
  Quotient.ind h d

/-- Maps out of `D_N`. -/
def dLift {W : Type} [TopologicalSpace W] (F : C(SOg m × Fib X N α, W))
    (hF : ∀ q q', dKey X q = dKey X q' → F q = F q') : C(DN X N α, W) :=
  ⟨Quotient.lift F hF, isQuotientMap_dMk.continuous_iff.mpr F.continuous⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem dLift_dMk {W : Type} [TopologicalSpace W] (F : C(SOg m × Fib X N α, W))
    (hF : ∀ q q', dKey X q = dKey X q' → F q = F q') (q : SOg m × Fib X N α) :
    dLift F hF (dMk q) = F q := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Equal keys: the rotations differ by an element of `G⁺_X` and the merged weights correspond. -/
theorem wt_of_dKey_eq (hX : Function.Injective X) {q q' : SOg m × Fib X N α}
    (h : dKey X q = dKey X q') :
    ∃ k : attGrp X, q'.1 = q.1 * k ∧ ∀ e, wt q'.2 e = wt q.2 (attPerm hX k e) := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hk : q.1⁻¹ * q'.1 ∈ attGrp X := QuotientGroup.eq.mp h1
  refine ⟨⟨_, hk⟩, by simp, fun e => ?_⟩
  have hm := mass_eq_of_lawKey_eq h2 (rot m q'.1 (X e))
  rw [wt, ← mass_rot q'.1, ← hm, wt, ← rot_attPerm hX]
  have : rot m q'.1 (X e) = rot m q.1 (rot m (q.1⁻¹ * q'.1) (X e)) := by
    rw [map_mul, orthEu_mul_apply, ← orthEu_mul_apply, ← map_mul, mul_inv_cancel, map_one,
      orthEu_one_apply]
  rw [this, mass_rot]

/-! ## The law map -/

/-- **The law map `D_N → B'_N(t)`**, `[g, z] ↦ g z`. -/
def lawD (X : ι → Eu m) (N : ℕ) (α : ℝ) : C(DN X N α, TLaw m N α) :=
  dLift ⟨fun q => BLaw.mk (rotLab q.1 q.2.1), by
    have h1 : Continuous fun q : SOg m × Fib X N α => (q.1, q.2.1) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous fun q : SOg m × Fib X N α => rotLab q.1 q.2.1 :=
      continuous_rotLab.comp (f := fun q : SOg m × Fib X N α => (q.1, q.2.1)) h1
    exact BLaw.continuous_mk.comp h2⟩ fun q q' h => by
      have h2 := (Prod.mk.inj h).2
      exact BLaw.mk_eq_mk_iff.mpr h2

omit [Fintype ι] [DecidableEq ι] in
theorem lawD_dMk (q : SOg m × Fib X N α) : lawD X N α (dMk q) = BLaw.mk (rotLab q.1 q.2.1) :=
  rfl

end DN

/-! ## The merge map -/

section Merge

variable (D : AttData m α X)

theorem wt_sub_ctr_mem (hX : Function.Injective X) (hP : HasIntPt X) (z : Fib X N α) :
    wt z - ctr hX ∈ plane X := by
  have h1 := wt_isBal hX z
  have h2 := ctr_isBal hX hP
  refine ⟨fun e he => absurd (mem_univ e) he, ?_, ?_⟩
  · simp only [Pi.sub_apply, sum_sub_distrib, h1.2.2.1, h2.2.2.1, sub_self]
  · simp only [Pi.sub_apply, sub_smul, sum_sub_distrib, h1.2.2.2, h2.2.2.2, sub_self]

/-- The merged weights, centred, as a point of the disk `P(X) - ctr`. -/
def mergeDisk (z : Fib X N α) : Disk (pGauge D.inj) :=
  ⟨⟨wt z - ctr D.inj, wt_sub_ctr_mem D.inj D.intPt z⟩, by
    rw [mem_diskSet_pGauge_iff D.inj D.intPt]
    convert wt_isBal D.inj z using 1
    simp⟩

theorem continuous_mergeDisk : Continuous (mergeDisk D : Fib X N α → _) :=
  (((continuous_wt D.inj).sub continuous_const).subtype_mk _).subtype_mk _

/-- The class in `D = SO(m) ×_{G⁺_X} P(X)` of a pair. -/
def attMkC (hX : Function.Injective X) : C(SOg m × Disk (pGauge hX), DStar hX) :=
  ⟨fun p => attMk _ _ _ p, continuous_quotient_mk'⟩

/-- **The merge map `D_N → SO(m) ×_{G⁺_X} P(X)`**, `[g, z] ↦ [g, wt z - ctr]`. -/
def merge : C(DN X N α, DStar D.inj) :=
  dLift ((attMkC D.inj).comp ⟨fun q => (q.1, mergeDisk D q.2),
    continuous_fst.prodMk ((continuous_mergeDisk D).comp continuous_snd)⟩) fun q q' h => by
    obtain ⟨k, hk1, hk2⟩ := wt_of_dKey_eq D.inj h
    change attMk _ _ _ ((q.1, mergeDisk D q.2) : SOg m × Disk (pGauge D.inj)) =
      attMk _ _ _ ((q'.1, mergeDisk D q'.2) : SOg m × Disk (pGauge D.inj))
    refine (attMk_smul _ _ _ k⁻¹ _).symm.trans ?_
    congr 1
    refine Prod.ext ?_ (Subtype.ext (Subtype.ext (funext fun e => ?_)))
    · change q.1 * ((k⁻¹ : attGrp X) : SOg m)⁻¹ = q'.1
      rw [hk1]; simp
    · change permL (attPerm D.inj k⁻¹) (wt q.2 - ctr D.inj) e = wt q'.2 e - ctr D.inj e
      rw [hk2, map_sub, Pi.sub_apply, map_inv]
      have hc := congrFun (permL_ctr D.inj k) (attPerm D.inj k e)
      simp only [permL_apply, Equiv.symm_apply_apply] at hc
      simp only [permL_apply, Equiv.Perm.inv_def, Equiv.symm_symm]
      rw [hc]

theorem merge_dMk (q : SOg m × Fib X N α) :
    merge D (dMk q) = attMk _ _ _ ((q.1, mergeDisk D q.2) : SOg m × Disk (pGauge D.inj)) :=
  rfl

end Merge

/-! ## Unsplitting: one label per point -/

section Unsplit

variable (hN : Fintype.card ι ≤ N)

/-- An injective labeling of the points of `X` by the first labels. -/
def enc (hN : Fintype.card ι ≤ N) (e : ι) : Fin N := Fin.castLE hN (Fintype.equivFin ι e)

omit [DecidableEq ι] in
theorem enc_injective : Function.Injective (enc hN : ι → Fin N) :=
  fun _ _ h => (Fintype.equivFin ι).injective (Fin.castLE_injective hN h)

/-- The point index of a label (a default point off the encoded labels). -/
def padIdx (e₀ : ι) (i : Fin N) : ι := if h : ∃ e, enc hN e = i then h.choose else e₀

omit [DecidableEq ι] in
theorem padIdx_enc (e₀ e : ι) : padIdx hN e₀ (enc hN e) = e := by
  have h : ∃ e', enc hN e' = enc hN e := ⟨e, rfl⟩
  rw [padIdx, dite_eq_left_of_eq_true (eq_true h)]
  exact enc_injective hN h.choose_spec

/-- The weights `q` on the encoded labels, zero elsewhere. -/
def padW (q : ι → ℝ) (i : Fin N) : ℝ := ∑ e, if enc hN e = i then q e else 0

omit [DecidableEq ι] in
theorem padW_enc (q : ι → ℝ) (e : ι) : padW hN q (enc hN e) = q e := by
  rw [padW, sum_eq_single e]
  · simp
  · intro e' _ he'
    have : enc hN e' ≠ enc hN e := fun h => he' (enc_injective hN h)
    simp [this]
  · simp

omit [DecidableEq ι] in
theorem padW_of_not (q : ι → ℝ) {i : Fin N} (hi : ∀ e, enc hN e ≠ i) : padW hN q i = 0 :=
  sum_eq_zero fun e _ => by simp [hi e]

omit [DecidableEq ι] in
/-- Sums over the padded tuple are sums over `X`. -/
theorem sum_padW {M : Type*} [AddCommMonoid M] (e₀ : ι) (q : ι → ℝ) (F : ι → ℝ → M)
    (hF : ∀ e, F e 0 = 0) : ∑ i, F (padIdx hN e₀ i) (padW hN q i) = ∑ e, F e (q e) := by
  classical
  have h1 := sum_subset (subset_univ (univ.image (enc hN)))
    (f := fun i => F (padIdx hN e₀ i) (padW hN q i)) fun i _ hi => by
      have hi' : ∀ e, enc hN e ≠ i := fun e he => hi (mem_image.mpr ⟨e, mem_univ e, he⟩)
      change F (padIdx hN e₀ i) (padW hN q i) = 0
      rw [padW_of_not hN q hi', hF]
  rw [← h1, sum_image fun a _ b _ h => enc_injective hN h]
  exact sum_congr rfl fun e _ => by rw [padIdx_enc, padW_enc]

variable (D : AttData m α X)

/-- A point of `X`. -/
def pt0 (D : AttData m α X) : ι := Classical.choice (by
  obtain ⟨p, hp, -⟩ := D.intPt
  by_contra h
  rw [not_nonempty_iff] at h
  have := hp.2.2.1
  rw [univ_eq_empty, sum_empty] at this
  exact zero_ne_one this)

theorem padTup_mem (q : ι → ℝ) (hq : IsBal X univ q) :
    ((fun i => X (padIdx hN (pt0 D) i)), padW hN q) ∈ balLab m N α fun _ => True := by
  refine ⟨⟨fun _ => D.unit _, fun i j _ => ?_⟩, trivial, ⟨fun i => ?_, fun i hi => absurd
    (mem_univ i) hi, ?_, ?_⟩⟩
  · by_cases h : padIdx hN (pt0 D) i = padIdx hN (pt0 D) j
    · change -α ≤ ⟪X (padIdx hN (pt0 D) i), X (padIdx hN (pt0 D) j)⟫
      rw [h, real_inner_self_eq_norm_sq, D.unit]; linarith [D.nonneg]
    · exact D.pair _ _ h
  · exact sum_nonneg fun e _ => by split_ifs <;> simp [hq.1 e]
  · have := sum_padW hN (pt0 D) q (fun _ w => w) fun _ => rfl
    rw [this]; exact hq.2.2.1
  · have := sum_padW hN (pt0 D) q (fun e w => w • X e) fun _ => zero_smul _ _
    rw [this]; exact hq.2.2.2

/-- The unsplit fibre point: weights `q` on one label per point of `X`. -/
def padFib (q : ι → ℝ) (hq : IsBal X univ q) : Fib X N α :=
  ⟨⟨_, padTup_mem hN D q hq⟩, fun _ => ⟨_, rfl⟩⟩

theorem wt_padFib (q : ι → ℝ) (hq : IsBal X univ q) : wt (padFib hN D q hq) = q := by
  classical
  funext e
  change mass (fun i => X (padIdx hN (pt0 D) i)) (padW hN q) (X e) = q e
  unfold mass
  have := sum_padW hN (pt0 D) q (fun e' w => if X e' = X e then w else 0) fun _ => by simp
  rw [this, sum_eq_single e]
  · simp
  · intro e' _ he'
    have : X e' ≠ X e := fun h => he' (D.inj h)
    simp [this]
  · simp

/-- Weighted sums over the rotated unsplit tuple. -/
theorem sum_padFib (g : SOg m) (q : ι → ℝ) (hq : IsBal X univ q) (f : Eu m × ℝ → ℝ) :
    ∑ i, fp (padFib hN D q hq) i * f (rot m g (fx (padFib hN D q hq) i),
      fp (padFib hN D q hq) i) = ∑ e, q e * f (rot m g (X e), q e) :=
  sum_padW hN (pt0 D) q (fun e w => w * f (rot m g (X e), w)) fun _ => zero_mul _

theorem mem_unsplit_aux (v : Disk (pGauge D.inj)) :
    IsBal X univ (ctr D.inj + ((v : plane X) : ι → ℝ)) :=
  (mem_diskSet_pGauge_iff D.inj D.intPt v.1).mp v.2

/-- The unsplit pair over a point of `SO(m) × P(X)`. -/
def unsplitTot (p : SOg m × Disk (pGauge D.inj)) : SOg m × Fib X N α :=
  (p.1, padFib hN D (ctr D.inj + ((p.2 : plane X) : ι → ℝ)) (mem_unsplit_aux D p.2))

theorem continuous_unsplitTot : Continuous (unsplitTot hN D : _ → SOg m × Fib X N α) := by
  refine continuous_fst.prodMk ?_
  refine ((Continuous.subtype_mk ?_ _).subtype_mk _)
  refine continuous_const.prodMk (continuous_pi fun i => ?_)
  refine continuous_finsetSum _ fun e _ => ?_
  split_ifs
  · exact (continuous_apply e).comp ((continuous_const.add (continuous_subtype_val.comp
      continuous_subtype_val)).comp continuous_snd)
  · exact continuous_const

/-- The unsplit vector of a point of the disk. -/
abbrev uVec (p : SOg m × Disk (pGauge D.inj)) : ι → ℝ := ctr D.inj + ((p.2 : plane X) : ι → ℝ)

theorem sum_unsplitTot (g : SOg m) (p : SOg m × Disk (pGauge D.inj)) (f : Eu m × ℝ → ℝ) :
    ∑ i, fp (unsplitTot hN D p).2 i * f (rot m g (fx (unsplitTot hN D p).2 i),
      fp (unsplitTot hN D p).2 i) = ∑ e, uVec D p e * f (rot m g (X e), uVec D p e) :=
  sum_padFib hN D g _ (mem_unsplit_aux D p.2) f

theorem uVec_smul (k : attGrp X) (p : AttTot (attGrp X) (pRep D.inj) (pGauge_pRep D.inj))
    (e : ι) : uVec D (k • p) e = uVec D p ((attPerm D.inj k).symm e) := by
  have hc := congrFun (permL_ctr D.inj k) e
  simp only [permL_apply] at hc
  change ctr D.inj e + permL (attPerm D.inj k) _ e = _
  rw [permL_apply, ← hc]
  rfl

theorem unsplitTot_smul (k : attGrp X) (p : AttTot (attGrp X) (pRep D.inj) (pGauge_pRep D.inj)) :
    dMk (unsplitTot hN D (k • p)) = dMk (unsplitTot hN D p) := by
  rw [dMk_eq_iff]
  refine Prod.ext ?_ ?_
  · change (((p : SOg m × _).1 * ((k : attGrp X) : SOg m)⁻¹ : SOg m) : SOg m ⧸ attGrp X) =
      (((p : SOg m × _).1 : SOg m) : SOg m ⧸ attGrp X)
    rw [QuotientGroup.eq]; simp
  · refine lawKey_eq_of_lawFun_eq fun f => ?_
    have h1 := sum_unsplitTot hN D (k • p).1 (k • p) f
    have h2 := sum_unsplitTot hN D (p : SOg m × _).1 p f
    refine h1.trans (Eq.trans ?_ h2.symm)
    set σ := attPerm D.inj k
    rw [← Equiv.sum_comp σ]
    refine sum_congr rfl fun e _ => ?_
    rw [uVec_smul, Equiv.symm_apply_apply]
    congr 3
    change rot m ((p : SOg m × _).1 * ((k : attGrp X) : SOg m)⁻¹) (X (σ e)) = _
    rw [map_mul, orthEu_mul_apply, map_inv, ← rot_attPerm D.inj, orthEu_inv_self_apply]

/-- **The unsplit map `SO(m) ×_{G⁺_X} P(X) → D_N`** (one label per point of `X`). -/
def unsplit : C(DStar D.inj, DN X N α) :=
  ⟨Quotient.lift (fun p => dMk (unsplitTot hN D p)) fun p p' hpp => by
      obtain ⟨k, rfl⟩ := MulAction.orbitRel_apply.mp hpp
      exact unsplitTot_smul hN D k p',
    continuous_quot_lift _ (continuous_dMk.comp (continuous_unsplitTot hN D))⟩

theorem unsplit_attMk (p : SOg m × Disk (pGauge D.inj)) :
    unsplit hN D (attMk _ _ _ p) = dMk (unsplitTot hN D p) := rfl

/-- **`merge ∘ unsplit = id`.** -/
theorem merge_unsplit (y : DStar D.inj) : merge D (unsplit hN D y) = y := by
  induction y using Quotient.ind with
  | _ p =>
    change attMk _ _ _ (((p : SOg m × _).1, mergeDisk D (unsplitTot hN D p).2) :
      SOg m × Disk (pGauge D.inj)) = attMk _ _ _ p
    congr 1
    refine Prod.ext rfl (Subtype.ext (Subtype.ext ?_))
    change wt (padFib hN D (uVec D p) (mem_unsplit_aux D (p : SOg m × _).2)) - ctr D.inj = _
    rw [wt_padFib]
    simp

end Unsplit

/-! ## The boundary `S_N` -/

section Bdry

variable (D : AttData m α X)

/-- **The boundary `S_N ⊆ D_N`**: the pairs whose law misses a point of its copy. -/
def SN (D : AttData m α X) (N : ℕ) : Set (DN X N α) := merge D ⁻¹' SStar D.inj

theorem isClosed_SN : IsClosed (SN D N) :=
  (isClosed_sStar D.inj D.intPt).preimage (merge D).continuous

theorem dMk_mem_SN_iff (q : SOg m × Fib X N α) : dMk q ∈ SN D N ↔ ∃ e, wt q.2 e = 0 := by
  change pGauge D.inj (mergeDisk D q.2).1 = 1 ↔ _
  rw [pGauge_eq_one_iff D.inj D.intPt]
  · simp [mergeDisk]
  · convert wt_isBal D.inj q.2 using 1
    simp [mergeDisk]

theorem unsplit_mem_SN (hN : Fintype.card ι ≤ N) {y : DStar D.inj} (hy : y ∈ SStar D.inj) :
    unsplit hN D y ∈ SN D N := by
  change merge D (unsplit hN D y) ∈ SStar D.inj
  rw [merge_unsplit]; exact hy

end Bdry

end SphericalRips.Attach
