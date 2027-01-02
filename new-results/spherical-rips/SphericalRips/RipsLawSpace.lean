import SphericalRips.RipsLawTilt
import TauCeti.Topology.Homotopy.Extension.NDRPair
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Order.Lattice

/-!
# Labeled balanced spaces and the radial collar

Manuscript, proof of Proposition `prop:descent` (*Weights*), in the non-merging form of the
law spaces. Fix the ambient dimension `m = d`, a number `N` of labels, a pair
bound `-α` in the no-small-circuit band (`BandParam m α`: `0 ≤ α`, `α (m - 1) < 1`, i.e. closed
diameter `arccos(-α) < ζ_{n-1}`), and a condition `C` on finite point sets.

* `balLab m N α C` (`E_N`): pairs `(x, p)` of a unit `N`-tuple with pair bound `-α` whose point
  set satisfies `C`, and a positive dependence `p ∈ P(x)` on its labels; its fibre over `x` is the
  balancing polytope `P(x)` (`mem_balLab_iff`). It is compact when `C` is closed
  (`isCompact_balLab`, `CClosed`; `cClosed_true` for the condition satisfied by every set).
* `zeroStr` (`A_N`): the pairs with a zero weight (the relative boundary of `P(x)`).
* `polyCenter x`: a continuous, `S_N`-equivariant interior point of `P(x)`, the balancing tilt of
  the uniform vector (`center_pos`, `continuousOn_center`, `center_comp_equiv`).
* `polyGauge`: the Minkowski gauge of `P(x)` about `polyCenter x`; it equals `1` exactly on `A_N`.
* `collarNDR`: **the radial collar** of `A_N` in `E_N`, as NDR data (`TauCeti.NDRPair`): the
  deformation pushes `p` radially away from `polyCenter x` inside `P(x)`, never moves `x`, fixes
  `A_N`, preserves every zero weight and commutes with relabeling (`collar_smul`).
  Hence `hasHomotopyExtensionProperty_zeroStr`: `A_N ⊂ E_N` is a cofibration.
* `ndrOrbitQuotient`: equivariant NDR data descend to the orbit space of a group action.
  Hence `hasHomotopyExtensionProperty_zeroStrQ`: `A_N/S_N ⊂ E_N/S_N` is a cofibration.
* `IsTiltable.of_posBases_eq`, `posBases_eq_of_isPreconnected`: the transport hook for
  Proposition `prop:descent` — along any connected family of tuples in the band the list of
  positive bases is constant, so the balancing tilt of a fixed weight vector stays defined.
-/

noncomputable section

open Finset Filter Topology Set unitInterval
open scoped RealInnerProductSpace

namespace SphericalRips.Law

/-! ## The band parameter -/

/-- The pair bound `-α` lies in the no-small-circuit band: `0 ≤ α` and `α (m - 1) < 1`. -/
def BandParam (m : ℕ) (α : ℝ) : Prop := 0 ≤ α ∧ α * ((m : ℝ) - 1) < 1

theorem BandParam.noSmall {m : ℕ} {α : ℝ} (h : BandParam m α) {ι : Type*} {x : ι → Eu m}
    (hx : x ∈ bandTup m ι α) (S : Finset ι) : NoSmall x S :=
  noSmall_of_mem_bandTup h.1 h.2 hx S

theorem bandTup_mono {m : ℕ} {ι : Type*} {α α' : ℝ} (h : α ≤ α') :
    bandTup m ι α ⊆ bandTup m ι α' :=
  fun _ hx => ⟨hx.1, fun i j hij => le_trans (by linarith) (hx.2 i j hij)⟩

/-! ## Transport of tiltability along connected families -/

section Transport

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem isTiltable_iff_of_posBases_eq {x x' : ι → Eu m} (h : posBasesOf x = posBasesOf x')
    (q : ι → ℝ) : IsTiltable x q ↔ IsTiltable x' q := by
  have hB : ∀ B, IsPosBasis x B ↔ IsPosBasis x' B := fun B => by
    rw [← mem_posBasesOf, ← mem_posBasesOf, h]
  simp only [IsTiltable, hB]

omit [DecidableEq ι] in
theorem IsTiltable.of_posBases_eq {x x' : ι → Eu m} {q : ι → ℝ} (hq : IsTiltable x q)
    (h : posBasesOf x = posBasesOf x') : IsTiltable x' q :=
  (isTiltable_iff_of_posBases_eq h q).mp hq

/-- **Lemma `lem:band`(2) along paths**: on a preconnected family of tuples in the band, the list
of positive bases is constant. -/
theorem posBases_eq_of_isPreconnected {α : ℝ} (hα : BandParam m α) {T : Type*}
    [TopologicalSpace T] [PreconnectedSpace T] {γ : T → ι → Eu m} (hγ : Continuous γ)
    (hband : ∀ t, γ t ∈ bandTup m ι α) (s t : T) : posBasesOf (γ s) = posBasesOf (γ t) := by
  let γ' : T → bandTup m ι α := fun t => ⟨γ t, hband t⟩
  have hγ' : Continuous γ' := hγ.subtype_mk _
  have hlc := (isLocallyConstant_posBases (ι := ι) hα.1 hα.2).comp_continuous hγ'
  exact hlc.apply_eq_of_preconnectedSpace s t

/-- A positive dependence of a tuple stays tiltable along every connected family of tuples in the
band through that tuple (the weight transport of Proposition `prop:descent`). -/
theorem isTiltable_of_isPreconnected {α : ℝ} (hα : BandParam m α) {T : Type*}
    [TopologicalSpace T] [PreconnectedSpace T] {γ : T → ι → Eu m} (hγ : Continuous γ)
    (hband : ∀ t, γ t ∈ bandTup m ι α) {s : T} {p : ι → ℝ} (hp : IsBal (γ s) univ p) (t : T) :
    IsTiltable (γ t) p :=
  (isTiltable_of_isBal (hα.noSmall (hband s) univ) hp).of_posBases_eq
    (posBases_eq_of_isPreconnected hα hγ hband s t)

end Transport

/-! ## The labeled balanced space `E_N` -/

section BalLab

variable {m N : ℕ}

/-- The labeled balanced space `E_N`: unit `N`-tuples with pair bound `-α` whose point set
satisfies `C`, together with a point of their balancing polytope. -/
def balLab (m N : ℕ) (α : ℝ) (C : Finset (Eu m) → Prop) :
    Set ((Fin N → Eu m) × (Fin N → ℝ)) :=
  {z | z.1 ∈ bandTup m (Fin N) α ∧ C (univ.image z.1) ∧ IsBal z.1 univ z.2}

/-- The space `E_N` as a type. -/
abbrev BalLab (m N : ℕ) (α : ℝ) (C : Finset (Eu m) → Prop) := ↥(balLab m N α C)

/-- The fibre of `E_N` over a tuple is its balancing polytope `P(x)`. -/
theorem mem_balLab_iff {α : ℝ} {C : Finset (Eu m) → Prop} {x : Fin N → Eu m}
    {p : Fin N → ℝ} :
    (x, p) ∈ balLab m N α C ↔ (x ∈ bandTup m (Fin N) α ∧ C (univ.image x)) ∧ IsBal x univ p :=
  and_assoc.symm

/-- The zero stratum `A_N ⊆ E_N`: pairs with a vanishing weight. -/
def zeroStr (m N : ℕ) (α : ℝ) (C : Finset (Eu m) → Prop) : Set (BalLab m N α C) :=
  {z | ∃ i, (z : (Fin N → Eu m) × (Fin N → ℝ)).2 i = 0}

/-- The condition `C` is closed on tuples in the band with full positive span (true for every
admissible condition, which is clopen there). -/
def CClosed (m N : ℕ) (α : ℝ) (C : Finset (Eu m) → Prop) : Prop :=
  IsClosed {x : Fin N → Eu m | x ∈ bandTup m (Fin N) α ∧ FullPosSpan x ∧ C (univ.image x)}

theorem isClosed_isBal {ι : Type*} [Fintype ι] (S : Finset ι) :
    IsClosed {z : (ι → Eu m) × (ι → ℝ) | IsBal z.1 S z.2} := by
  have : {z : (ι → Eu m) × (ι → ℝ) | IsBal z.1 S z.2} = (⋂ i, {z | 0 ≤ z.2 i}) ∩
      (⋂ i, ⋂ (_ : i ∉ S), {z | z.2 i = 0}) ∩
      {z | ∑ i ∈ S, z.2 i = 1} ∩ {z | ∑ i ∈ S, z.2 i • z.1 i = 0} := by
    ext z
    simp only [IsBal, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  rw [this]
  refine (((isClosed_iInter fun i => isClosed_le continuous_const ?_).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const)).inter
    (isClosed_eq ?_ continuous_const)).inter (isClosed_eq ?_ continuous_const) <;> fun_prop

theorem cClosed_true (α : ℝ) (hα : BandParam m α) : CClosed m N α fun _ => True := by
  have : {x : Fin N → Eu m | x ∈ bandTup m (Fin N) α ∧ FullPosSpan x ∧ True} =
      bandTup m (Fin N) α ∩ {x | ∃ p, IsBal x univ p} := by
    ext x
    simp only [Set.mem_ofPred_eq, and_true, Set.mem_inter_iff]
    constructor
    · rintro ⟨hx, hF⟩; exact ⟨hx, hF.exists_isBal⟩
    · rintro ⟨hx, hb⟩
      exact ⟨hx, (fullPosSpan_iff_exists_isBal (hα.noSmall hx univ)).mpr hb⟩
  rw [CClosed, this]
  exact (isClosed_bandTup α).inter (isClosed_setOf_exists_isBal univ)

theorem balLab_eq {α : ℝ} (hα : BandParam m α) (C : Finset (Eu m) → Prop) :
    balLab m N α C = Prod.fst ⁻¹'
      {x : Fin N → Eu m | x ∈ bandTup m (Fin N) α ∧ FullPosSpan x ∧ C (univ.image x)} ∩
      {z | IsBal z.1 univ z.2} := by
  ext ⟨x, p⟩
  simp only [balLab, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨hx, hC, hp⟩
    exact ⟨⟨hx, (fullPosSpan_iff_exists_isBal (hα.noSmall hx univ)).mpr ⟨p, hp⟩, hC⟩, hp⟩
  · rintro ⟨⟨hx, -, hC⟩, hp⟩; exact ⟨hx, hC, hp⟩

theorem isClosed_balLab {α : ℝ} (hα : BandParam m α) {C : Finset (Eu m) → Prop}
    (hC : CClosed m N α C) : IsClosed (balLab m N α C) := by
  rw [balLab_eq hα C]
  exact (hC.preimage continuous_fst).inter (isClosed_isBal univ)

/-- **Compactness of `E_N`.** -/
theorem isCompact_balLab {α : ℝ} (hα : BandParam m α) {C : Finset (Eu m) → Prop}
    (hC : CClosed m N α C) : IsCompact (balLab m N α C) := by
  have hK : IsCompact ((Set.univ.pi fun _ : Fin N => Metric.closedBall (0 : Eu m) 1) ×ˢ
      (Set.univ.pi fun _ : Fin N => Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)
  refine hK.of_isClosed_subset (isClosed_balLab hα hC) ?_
  rintro ⟨x, p⟩ ⟨hx, -, hp⟩
  refine ⟨fun i _ => ?_, fun i _ => ⟨hp.1 i, ?_⟩⟩
  · simp [hx.1 i]
  · rw [← hp.2.2.1]; exact single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

instance {α : ℝ} {C : Finset (Eu m) → Prop} [Fact (BandParam m α)] [Fact (CClosed m N α C)] :
    CompactSpace (BalLab m N α C) :=
  isCompact_iff_compactSpace.mp (isCompact_balLab Fact.out Fact.out)

theorem isClosed_zeroStr (α : ℝ) (C : Finset (Eu m) → Prop) :
    IsClosed (zeroStr m N α C) := by
  have : zeroStr m N α C =
      ⋃ i, {z : BalLab m N α C | (z : (Fin N → Eu m) × (Fin N → ℝ)).2 i = 0} :=
    Set.ext fun z => by simp only [zeroStr, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [this]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq
    ((continuous_apply i).comp continuous_subtype_val.snd) continuous_const

theorem BalLab.pos_card {α : ℝ} {C : Finset (Eu m) → Prop} (z : BalLab m N α C) : 0 < N := by
  by_contra h
  have hN : N = 0 := by omega
  subst hN
  have := z.2.2.2.2.2.1
  simp at this

end BalLab

/-! ## The relabeling action -/

section Action

variable {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop}

theorem image_comp_equiv (x : Fin N → Eu m) (ρ : Equiv.Perm (Fin N)) :
    (Finset.univ : Finset (Fin N)).image (x ∘ ρ) = Finset.univ.image x := by
  ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨ρ i, hi⟩, fun ⟨i, hi⟩ => ⟨ρ.symm i, by simpa using hi⟩⟩

theorem isBal_comp_equiv {x : Fin N → Eu m} {p : Fin N → ℝ} (ρ : Equiv.Perm (Fin N))
    (hp : IsBal x univ p) : IsBal (x ∘ ρ) univ (p ∘ ρ) := by
  refine ⟨fun i => hp.1 _, fun i hi => absurd (Finset.mem_univ i) hi, ?_, ?_⟩
  · rw [← hp.2.2.1]; exact Equiv.sum_comp ρ p
  · rw [← hp.2.2.2]; exact Equiv.sum_comp ρ (fun i => p i • x i)

theorem comp_equiv_mem_balLab {z : (Fin N → Eu m) × (Fin N → ℝ)} (hz : z ∈ balLab m N α C)
    (ρ : Equiv.Perm (Fin N)) : (z.1 ∘ ρ, z.2 ∘ ρ) ∈ balLab m N α C := by
  obtain ⟨⟨hu, hb⟩, hC, hp⟩ := hz
  refine ⟨⟨fun i => hu _, fun i j hij => hb _ _ (ρ.injective.ne hij)⟩, ?_,
    isBal_comp_equiv ρ hp⟩
  rw [image_comp_equiv]; exact hC

/-- The relabeling action of `S_N` on `E_N`: `(ρ • (x, p))ᵢ = (x, p)_{ρ⁻¹ i}`. -/
instance : MulAction (Equiv.Perm (Fin N)) (BalLab m N α C) where
  smul ρ z := ⟨(z.1.1 ∘ ρ.symm, z.1.2 ∘ ρ.symm), comp_equiv_mem_balLab z.2 ρ.symm⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem coe_smul (ρ : Equiv.Perm (Fin N)) (z : BalLab m N α C) :
    ((ρ • z : BalLab m N α C) : (Fin N → Eu m) × (Fin N → ℝ)) =
      (z.1.1 ∘ ρ.symm, z.1.2 ∘ ρ.symm) := rfl

instance : ContinuousConstSMul (Equiv.Perm (Fin N)) (BalLab m N α C) where
  continuous_const_smul ρ := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_pi fun i => (continuous_apply (ρ.symm i)).comp
      continuous_subtype_val.fst).prodMk
      (continuous_pi fun i => (continuous_apply (ρ.symm i)).comp continuous_subtype_val.snd)

theorem smul_mem_zeroStr_iff (ρ : Equiv.Perm (Fin N)) (z : BalLab m N α C) :
    ρ • z ∈ zeroStr m N α C ↔ z ∈ zeroStr m N α C := by
  simp only [zeroStr, Set.mem_ofPred_eq, coe_smul, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨i, hi⟩ => ⟨ρ i, by simpa using hi⟩⟩

end Action

/-! ## The center of the balancing polytope -/

section Center

variable {m N : ℕ}

/-- The uniform weight vector. -/
def unifW (N : ℕ) : Fin N → ℝ := fun _ => (N : ℝ)⁻¹

/-- An interior point of `P(x)`: the balancing tilt of the uniform vector. It is continuous and
`S_N`-equivariant, and it has all coordinates positive. -/
def polyCenter (x : Fin N → Eu m) : Fin N → ℝ := balTilt x (unifW N)

variable {α : ℝ} {C : Finset (Eu m) → Prop}

theorem isTiltable_unifW (hα : BandParam m α) {z : (Fin N → Eu m) × (Fin N → ℝ)}
    (hz : z ∈ balLab m N α C) : IsTiltable z.1 (unifW N) := by
  obtain ⟨hx, -, hp⟩ := hz
  have hN : 0 < N := by
    by_contra h
    have : N = 0 := by omega
    subst this
    have := hp.2.2.1; simp at this
  obtain ⟨B, -, hB⟩ := exists_isPosBasis_of_isBal (hα.noSmall hx univ) hp
  exact ⟨fun _ => by simp [unifW], B, hB, fun _ _ => by simp [unifW]; exact_mod_cast hN⟩

theorem center_isBal (hα : BandParam m α) {z : (Fin N → Eu m) × (Fin N → ℝ)}
    (hz : z ∈ balLab m N α C) : IsBal z.1 univ (polyCenter z.1) :=
  balTilt_isBal (isTiltable_unifW hα hz)

theorem center_pos (hα : BandParam m α) {z : (Fin N → Eu m) × (Fin N → ℝ)}
    (hz : z ∈ balLab m N α C) (i : Fin N) : 0 < polyCenter z.1 i := by
  rw [polyCenter, balTilt_pos_iff (isTiltable_unifW hα hz)]
  have hN : 0 < N := BalLab.pos_card (⟨z, hz⟩ : BalLab m N α C)
  simp [unifW]; exact_mod_cast hN

theorem continuousOn_center (hα : BandParam m α) :
    ContinuousOn (fun z : (Fin N → Eu m) × (Fin N → ℝ) => polyCenter z.1) (balLab m N α C) := by
  have h := (continuousOn_balTilt (m := m) (ι := Fin N)).comp
    (f := fun z : (Fin N → Eu m) × (Fin N → ℝ) => (z.1, unifW N))
    (continuous_fst.prodMk continuous_const).continuousOn
    (fun z hz => show IsTiltable _ _ from isTiltable_unifW (C := C) (z := z) hα hz)
  exact h

theorem center_comp_equiv (x : Fin N → Eu m) (ρ : Equiv.Perm (Fin N)) :
    polyCenter (x ∘ ρ) = polyCenter x ∘ ρ := by
  have h := balTilt_comp_equiv (x := x) (q := unifW N) ρ
  have hu : unifW N ∘ ρ = unifW N := rfl
  rw [hu] at h
  exact h

end Center

/-! ## The gauge and the radial collar -/

section Collar

variable {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop}

/-- The Minkowski gauge of `P(x)` about its center, clipped to `[0, 1]`:
`g(x, p) = maxᵢ (1 - pᵢ / cᵢ(x))`. -/
def polyGauge (z : (Fin N → Eu m) × (Fin N → ℝ)) : I :=
  univ.sup fun i => Set.projIcc 0 1 zero_le_one (1 - z.2 i / polyCenter z.1 i)

theorem continuousOn_gauge (hα : BandParam m α) :
    ContinuousOn (polyGauge (m := m) (N := N)) (balLab m N α C) := by
  unfold polyGauge
  refine ContinuousOn.finset_sup_apply fun i _ => ?_
  refine continuous_projIcc.comp_continuousOn ?_
  refine continuousOn_const.sub (ContinuousOn.div ?_ ?_ fun z hz => (center_pos hα hz i).ne')
  · exact ((continuous_apply i).comp continuous_snd).continuousOn
  · exact (continuous_apply i).comp_continuousOn (continuousOn_center hα)

theorem le_gauge (hα : BandParam m α) {z : (Fin N → Eu m) × (Fin N → ℝ)}
    (hz : z ∈ balLab m N α C) (i : Fin N) : 1 - z.2 i / polyCenter z.1 i ≤ (polyGauge z : ℝ) := by
  have h1 : 1 - z.2 i / polyCenter z.1 i ≤ 1 := by
    have := div_nonneg (hz.2.2.1 i) (center_pos hα hz i).le; linarith
  calc 1 - z.2 i / polyCenter z.1 i
      ≤ (Set.projIcc 0 1 zero_le_one (1 - z.2 i / polyCenter z.1 i) : ℝ) := by
        rw [Set.coe_projIcc]; exact le_max_of_le_right (le_min h1 le_rfl)
    _ ≤ (polyGauge z : ℝ) := by
        exact_mod_cast le_sup (f := fun i => Set.projIcc 0 1 zero_le_one
          (1 - z.2 i / polyCenter z.1 i)) (Finset.mem_univ i)

theorem exists_eq_gauge (hα : BandParam m α) {z : (Fin N → Eu m) × (Fin N → ℝ)}
    (hz : z ∈ balLab m N α C) (hg : 0 < (polyGauge z : ℝ)) :
    ∃ i, 1 - z.2 i / polyCenter z.1 i = (polyGauge z : ℝ) := by
  have hN : (univ : Finset (Fin N)).Nonempty :=
    univ_nonempty_iff.mpr ⟨⟨0, BalLab.pos_card (⟨z, hz⟩ : BalLab m N α C)⟩⟩
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup univ hN
    (fun i => Set.projIcc 0 1 zero_le_one (1 - z.2 i / polyCenter z.1 i))
  refine ⟨i, ?_⟩
  have hi' : (polyGauge z : ℝ) =
      (Set.projIcc 0 1 zero_le_one (1 - z.2 i / polyCenter z.1 i) : ℝ) := by
    rw [polyGauge, hi]
  have h1 : 1 - z.2 i / polyCenter z.1 i ≤ 1 := by
    have := div_nonneg (hz.2.2.1 i) (center_pos hα hz i).le; linarith
  rw [hi', Set.coe_projIcc] at hg ⊢
  rcases le_total 0 (1 - z.2 i / polyCenter z.1 i) with h0 | h0
  · rw [min_eq_right h1, max_eq_right h0]
  · rw [min_eq_right h1, max_eq_left h0] at hg; exact absurd hg (lt_irrefl 0)

theorem gauge_eq_one_iff (hα : BandParam m α) {z : (Fin N → Eu m) × (Fin N → ℝ)}
    (hz : z ∈ balLab m N α C) : polyGauge z = 1 ↔ ∃ i, z.2 i = 0 := by
  constructor
  · intro h
    have hg : (polyGauge z : ℝ) = 1 := by rw [h]; rfl
    obtain ⟨i, hi⟩ := exists_eq_gauge hα hz (by rw [hg]; exact one_pos)
    rw [hg] at hi
    refine ⟨i, ?_⟩
    have hc := center_pos hα hz i
    have : z.2 i / polyCenter z.1 i = 0 := by linarith
    rcases div_eq_zero_iff.mp this with h | h
    · exact h
    · exact absurd h hc.ne'
  · rintro ⟨i, hi⟩
    have := le_gauge hα hz i
    rw [hi, zero_div, sub_zero] at this
    apply Subtype.ext
    rw [Set.Icc.coe_one]
    exact le_antisymm (polyGauge z).2.2 this

theorem gauge_comp_equiv (z : (Fin N → Eu m) × (Fin N → ℝ)) (ρ : Equiv.Perm (Fin N)) :
    polyGauge (z.1 ∘ ρ, z.2 ∘ ρ) = polyGauge z := by
  unfold polyGauge
  simp only [center_comp_equiv, Function.comp_apply]
  apply le_antisymm
  · exact Finset.sup_le fun i _ => le_sup (f := fun i => Set.projIcc 0 1 zero_le_one
      (1 - z.2 i / polyCenter z.1 i)) (Finset.mem_univ (ρ i))
  · refine Finset.sup_le fun i _ => ?_
    have := le_sup (f := fun i => Set.projIcc 0 1 zero_le_one
      (1 - z.2 (ρ i) / polyCenter z.1 (ρ i))) (Finset.mem_univ (ρ.symm i))
    simpa using this

/-- The radial stretch factor `κ(s, g) = (1 - s) + s / max(g, 1/2)`. -/
def stretch (s : I) (g : I) : ℝ := (1 - (s : ℝ)) + s / max (g : ℝ) (1 / 2)

theorem stretch_nonneg (s g : I) : 0 ≤ stretch s g := by
  unfold stretch
  have := s.2.2
  have : 0 < max (g : ℝ) (1 / 2) := lt_max_of_lt_right (by norm_num)
  have : 0 ≤ (s : ℝ) / max (g : ℝ) (1 / 2) := div_nonneg s.2.1 this.le
  linarith

theorem stretch_mul_le (s g : I) : stretch s g * g ≤ 1 := by
  unfold stretch
  have hs0 := s.2.1; have hs1 := s.2.2; have hg0 := g.2.1; have hg1 := g.2.2
  rcases le_total (g : ℝ) (1 / 2) with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]
    have hgpos : (0 : ℝ) < g := by linarith
    rw [add_mul, div_mul_cancel₀ _ hgpos.ne']; nlinarith

theorem stretch_zero (g : I) : stretch 0 g = 1 := by simp [stretch]

theorem stretch_one_left {g : I} (hg : (g : ℝ) = 1) (s : I) : stretch s g = 1 := by
  simp only [stretch, hg]; norm_num

/-- The collar deformation of the weights: `p ↦ c + κ (p - c)`. -/
def collarW (s : I) (z : (Fin N → Eu m) × (Fin N → ℝ)) : Fin N → ℝ :=
  fun i => polyCenter z.1 i + stretch s (polyGauge z) * (z.2 i - polyCenter z.1 i)

theorem collarW_mem (hα : BandParam m α) (s : I) {z : (Fin N → Eu m) × (Fin N → ℝ)}
    (hz : z ∈ balLab m N α C) : (z.1, collarW s z) ∈ balLab m N α C := by
  obtain ⟨hx, hC, hp⟩ := hz
  have hc := center_isBal hα ⟨hx, hC, hp⟩
  refine ⟨hx, hC, fun i => ?_, fun i hi => absurd (Finset.mem_univ i) hi, ?_, ?_⟩
  · have hci := center_pos hα ⟨hx, hC, hp⟩ i
    have hle := le_gauge hα ⟨hx, hC, hp⟩ i
    have hκ := stretch_nonneg s (polyGauge z)
    have hκg := stretch_mul_le s (polyGauge z)
    simp only [collarW]
    have key : z.2 i - polyCenter z.1 i = -(polyCenter z.1 i * (1 - z.2 i / polyCenter z.1 i)) := by
      field_simp; ring
    rw [key]
    have h1 : stretch s (polyGauge z) * (1 - z.2 i / polyCenter z.1 i) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hle hκ) hκg
    nlinarith
  · simp only [collarW, sum_add_distrib, ← mul_sum, sum_sub_distrib, hc.2.2.1, hp.2.2.1]
    ring
  · simp only [collarW, add_smul, sum_add_distrib, mul_smul, ← smul_sum, sub_smul,
      sum_sub_distrib, hc.2.2.2, hp.2.2.2]
    simp

/-- The radial collar deformation of `E_N`. -/
def collarMap (hα : BandParam m α) (q : I × BalLab m N α C) : BalLab m N α C :=
  ⟨(q.2.1.1, collarW q.1 q.2.1), collarW_mem hα q.1 q.2.2⟩

theorem continuous_collarMap (hα : BandParam m α) :
    Continuous (collarMap (m := m) (N := N) (C := C) hα) := by
  have hc : Continuous fun z : BalLab m N α C => polyCenter z.1.1 :=
    (continuousOn_center hα).comp_continuous continuous_subtype_val fun z => z.2
  have hg : Continuous fun z : BalLab m N α C => polyGauge z.1 :=
    (continuousOn_gauge hα).comp_continuous continuous_subtype_val fun z => z.2
  have hst : Continuous fun q : I × I => stretch q.1 q.2 := by
    unfold stretch
    refine (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add ?_
    refine (continuous_subtype_val.comp continuous_fst).div
      ((continuous_subtype_val.comp continuous_snd).max continuous_const) fun q => ?_
    exact (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  refine Continuous.subtype_mk ?_ _
  refine (continuous_subtype_val.fst.comp continuous_snd).prodMk (continuous_pi fun i => ?_)
  simp only [collarW]
  have hci : Continuous fun q : I × BalLab m N α C => polyCenter q.2.1.1 i :=
    (continuous_apply i).comp (hc.comp continuous_snd)
  refine hci.add ((hst.comp (continuous_fst.prodMk (hg.comp continuous_snd))).mul
    ((((continuous_apply i).comp continuous_subtype_val.snd).comp continuous_snd).sub hci))

/-- The control function `u = min(1, 2 (1 - g))`: it vanishes exactly on `A_N`, and `u < 1`
exactly where `g > 1/2`. -/
def collarControl (z : BalLab m N α C) : I :=
  Set.projIcc 0 1 zero_le_one (2 * (1 - (polyGauge z.1 : ℝ)))

/-- **The radial collar** of the zero stratum `A_N ⊂ E_N`, as NDR data. -/
def collarNDR (hα : BandParam m α) : TauCeti.NDRPair (zeroStr m N α C) where
  control := ⟨collarControl, by
    unfold collarControl
    exact continuous_projIcc.comp (continuous_const.mul (continuous_const.sub
      (continuous_subtype_val.comp ((continuousOn_gauge hα).comp_continuous
        continuous_subtype_val fun z => z.2))))⟩
  control_eq_zero_iff z := by
    simp only [ContinuousMap.coe_mk, collarControl]
    rw [zeroStr, Set.mem_ofPred_eq, ← gauge_eq_one_iff hα z.2]
    have hg1 := (polyGauge z.1).2.2
    constructor
    · intro h
      have h' := congrArg Subtype.val h
      rw [Set.coe_projIcc] at h'
      simp only [Set.Icc.coe_zero] at h'
      apply Subtype.ext
      have : 2 * (1 - (polyGauge z.1 : ℝ)) ≤ 0 := by
        by_contra hc; push Not at hc
        have : (0 : ℝ) < min 1 (2 * (1 - (polyGauge z.1 : ℝ))) := lt_min one_pos hc
        have := le_max_right (0 : ℝ) (min 1 (2 * (1 - (polyGauge z.1 : ℝ))))
        linarith
      change (polyGauge z.1 : ℝ) = 1
      linarith
    · intro h
      rw [h]
      apply Subtype.ext
      simp
  deformation := ⟨collarMap hα, continuous_collarMap hα⟩
  deformation_zero z := by
    apply Subtype.ext
    change ((z.1.1, collarW 0 z.1) : (Fin N → Eu m) × (Fin N → ℝ)) = z.1
    refine Prod.ext rfl (funext fun i => ?_)
    simp [collarW, stretch_zero]
  deformation_of_mem t z hz := by
    have hg : polyGauge z.1 = 1 := (gauge_eq_one_iff hα z.2).mpr hz
    apply Subtype.ext
    change ((z.1.1, collarW t z.1) : (Fin N → Eu m) × (Fin N → ℝ)) = z.1
    refine Prod.ext rfl (funext fun i => ?_)
    simp [collarW, stretch_one_left (show ((polyGauge z.1 : I) : ℝ) = 1 by rw [hg]; rfl)]
  deformation_one_mem {z} hz := by
    simp only [ContinuousMap.coe_mk, collarControl] at hz
    have hgt : (1 : ℝ) / 2 < polyGauge z.1 := by
      have h' : (Set.projIcc 0 1 zero_le_one (2 * (1 - (polyGauge z.1 : ℝ))) : ℝ) < 1 := hz
      rw [Set.coe_projIcc] at h'
      by_contra hc; push Not at hc
      have : (1 : ℝ) ≤ 2 * (1 - (polyGauge z.1 : ℝ)) := by linarith
      rw [min_eq_left this, max_eq_right zero_le_one] at h'
      exact lt_irrefl _ h'
    obtain ⟨i, hi⟩ := exists_eq_gauge hα z.2 (by linarith)
    refine ⟨i, ?_⟩
    simp only [ContinuousMap.coe_mk, collarMap, collarW]
    have hgpos : (0 : ℝ) < polyGauge z.1 := by linarith
    have hst : stretch 1 (polyGauge z.1) = 1 / (polyGauge z.1 : ℝ) := by
      simp only [stretch, Set.Icc.coe_one, sub_self, zero_add, max_eq_left hgt.le]
    rw [hst]
    have hci := center_pos hα z.2 i
    have : z.1.2 i - polyCenter z.1.1 i = -(polyCenter z.1.1 i * (polyGauge z.1 : ℝ)) := by
      rw [← hi]; field_simp; ring
    rw [this]
    field_simp
    ring

theorem collarW_comp_equiv (t : I) (z : (Fin N → Eu m) × (Fin N → ℝ)) (ρ : Equiv.Perm (Fin N)) :
    collarW t (z.1 ∘ ρ, z.2 ∘ ρ) = collarW t z ∘ ρ := by
  funext i
  simp [collarW, gauge_comp_equiv, center_comp_equiv]

/-- The collar deformation commutes with relabeling. -/
theorem collar_smul (hα : BandParam m α) (ρ : Equiv.Perm (Fin N)) (t : I)
    (z : BalLab m N α C) :
    (collarNDR hα).deformation (t, ρ • z) = ρ • (collarNDR hα).deformation (t, z) := by
  apply Subtype.ext
  change ((z.1.1 ∘ ρ.symm, collarW t (z.1.1 ∘ ρ.symm, z.1.2 ∘ ρ.symm)) :
    (Fin N → Eu m) × (Fin N → ℝ)) = (z.1.1 ∘ ρ.symm, collarW t z.1 ∘ ρ.symm)
  rw [collarW_comp_equiv]

theorem collarControl_smul (ρ : Equiv.Perm (Fin N)) (z : BalLab m N α C) :
    collarControl (ρ • z) = collarControl z := by
  simp only [collarControl, coe_smul]
  rw [gauge_comp_equiv]

/-- **The zero stratum is a cofibration**: `A_N ⊂ E_N` has the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_zeroStr (hα : BandParam m α) :
    TauCeti.HasHomotopyExtensionProperty (zeroStr m N α C) :=
  (collarNDR hα).hasHomotopyExtensionProperty

end Collar

/-! ## Equivariant NDR data on orbit spaces -/

section OrbitQuotient

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {A : Set X}

/-- **Equivariant NDR data descend to the orbit space** of a group action: if the control
function is invariant and the deformation is equivariant, the image of `A` in the orbit space
`X / G` carries NDR data, hence is a cofibration. -/
def ndrOrbitQuotient (Nd : TauCeti.NDRPair A)
    (hu : ∀ (g : G) x, Nd.control (g • x) = Nd.control x)
    (hH : ∀ (g : G) t x, Nd.deformation (t, g • x) = g • Nd.deformation (t, x)) :
    TauCeti.NDRPair (Quotient.mk (MulAction.orbitRel G X) '' A) := by
  let π := Quotient.mk (MulAction.orbitRel G X)
  have hπ : Topology.IsQuotientMap π := (MulAction.isOpenQuotientMap_quotientMk).isQuotientMap
  have hrel : ∀ a b : X, MulAction.orbitRel G X a b → ∃ g : G, a = g • b := by
    intro a b hab
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp hab
    exact ⟨g, hg.symm⟩
  have hA : ∀ (g : G) x, g • x ∈ A ↔ x ∈ A := by
    intro g x
    rw [← Nd.control_eq_zero_iff, ← Nd.control_eq_zero_iff, hu]
  have hmemA : ∀ x, π x ∈ π '' A ↔ x ∈ A := by
    intro x
    constructor
    · rintro ⟨a, ha, hax⟩
      obtain ⟨g, hg⟩ := hrel x a (Quotient.exact hax.symm)
      rw [hg, hA]; exact ha
    · intro hx; exact ⟨x, hx, rfl⟩
  let u : MulAction.orbitRel.Quotient G X → I := Quotient.lift Nd.control fun a b hab => by
    obtain ⟨g, rfl⟩ := hrel a b hab; exact hu g b
  have hu_c : Continuous u := hπ.continuous_iff.mpr Nd.control.continuous
  let H : I × (MulAction.orbitRel.Quotient G X) → MulAction.orbitRel.Quotient G X :=
    fun q => Quotient.liftOn q.2
    (fun x => π (Nd.deformation (q.1, x))) fun a b hab => by
      obtain ⟨g, rfl⟩ := hrel a b hab
      change π _ = π _
      rw [hH]
      exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)
  have hH_c : Continuous H := by
    refine hπ.continuous_lift_prod_right ?_
    exact continuous_quot_mk.comp Nd.deformation.continuous
  exact
    { control := ⟨u, hu_c⟩
      control_eq_zero_iff := by
        intro q
        induction q using Quotient.inductionOn with
        | h x =>
          change Nd.control x = 0 ↔ π x ∈ π '' A
          rw [hmemA, Nd.control_eq_zero_iff]
      deformation := ⟨H, hH_c⟩
      deformation_zero := by
        intro q
        induction q using Quotient.inductionOn with
        | h x => change π (Nd.deformation (0, x)) = π x; rw [Nd.deformation_zero]
      deformation_of_mem := by
        intro t q hq
        induction q using Quotient.inductionOn with
        | h x =>
          change π (Nd.deformation (t, x)) = π x
          rw [Nd.deformation_of_mem t ((hmemA x).mp hq)]
      deformation_one_mem := by
        intro q hq
        induction q using Quotient.inductionOn with
        | h x =>
          change π (Nd.deformation (1, x)) ∈ π '' A
          exact (hmemA _).mpr (Nd.deformation_one_mem hq) }

end OrbitQuotient

/-! ## The orbit space `E_N / S_N` -/

section Quotient

variable {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop}

/-- The orbit space `E_N / S_N`. -/
abbrev BalLabQ (m N : ℕ) (α : ℝ) (C : Finset (Eu m) → Prop) :=
  MulAction.orbitRel.Quotient (Equiv.Perm (Fin N)) (BalLab m N α C)

/-- The radial collar of `A_N / S_N` in `E_N / S_N`. -/
def collarNDRQ (hα : BandParam m α) :
    TauCeti.NDRPair (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin N)) (BalLab m N α C)) ''
      zeroStr m N α C) :=
  ndrOrbitQuotient (collarNDR hα) (fun ρ z => collarControl_smul ρ z)
    (fun ρ t z => collar_smul hα ρ t z)

/-- **`A_N / S_N ⊂ E_N / S_N` is a cofibration.** -/
theorem hasHomotopyExtensionProperty_zeroStrQ (hα : BandParam m α) :
    TauCeti.HasHomotopyExtensionProperty
      (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin N)) (BalLab m N α C)) ''
        zeroStr m N α C) :=
  (collarNDRQ hα).hasHomotopyExtensionProperty

end Quotient

end SphericalRips.Law
