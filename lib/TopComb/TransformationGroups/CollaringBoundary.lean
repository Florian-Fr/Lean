module

public import TopComb.TransformationGroups.CollaringTheorem
public import TopComb.TransformationGroups.LocallySmooth
public import TopComb.TransformationGroups.OrbitStructure
public import TopComb.TransformationGroups.OrbitSpace

/-!
# Locally smooth actions on manifolds with boundary

Local smoothness at boundary points, in the form used in Theorem V.1.5 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 229: a boundary point
`x` has a slice `S` with a homeomorphism `S ≅ V × [0, ∞)`, on which `G_x` acts orthogonally on
`V = ℝᵐ` and trivially on `[0, ∞)`, carrying `S ∩ B` to `V × {0}`.

* `TopComb.IsLinearBoundarySlice G B x S`: such a slice at a point of `B`;
* `TopComb.IsLocallySmoothWithBoundary G M B`: linear slices at the points off `B` and linear
  boundary slices at the points of `B`;
* `TopComb.Collaring.exists_local_collar_orbitSpace`: a linear boundary slice at `x` gives a
  collar of a neighbourhood of `G(x)` in `B/G` in `M/G` preserving the orbit structure.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Function MulAction

namespace TopComb

section Definitions

variable (G : Type*) {M : Type*} [Group G] [MulAction G M] [TopologicalSpace G]
  [TopologicalSpace M]

/-- **Linear boundary slice.** A slice `S` at `x` with a continuous orthogonal representation
`ρ : G_x →* O(m)` and a homeomorphism `e : S ≃ₜ ℝᵐ × [0, ∞)` such that
`e⁻¹(ρ(h) v, t) = h • e⁻¹(v, t)` for `h ∈ G_x`, and such that `e⁻¹(v, t)` lies in `B` exactly when
`t = 0`. -/
def IsLinearBoundarySlice (B : Set M) (x : M) (S : Set M) : Prop :=
  IsSlice G x S ∧ ∃ (m : ℕ) (ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ)
    (e : S ≃ₜ EuclideanSpace ℝ (Fin m) × Ici (0 : ℝ)), Continuous ρ ∧
    (∀ (h : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)) (t : Ici (0 : ℝ)),
      ((e.symm (orthogonalOp ρ h v, t) : S) : M) = (h : G) • (e.symm (v, t) : M)) ∧
    ∀ p, ((e.symm p : S) : M) ∈ B ↔ (p.2 : ℝ) = 0

/-- **Locally smooth action on a manifold with boundary `B`** (the hypothesis of Bredon,
*Introduction to Compact Transformation Groups*, Theorem V.1.5, p. 229). Every point off `B` has
a linear slice `≅ ℝᵐ`, and every point of `B` has a linear boundary slice `≅ ℝᵐ × [0, ∞)`. -/
def IsLocallySmoothWithBoundary (M : Type*) [MulAction G M] [TopologicalSpace M] (B : Set M) :
    Prop :=
  (∀ x ∉ B, ∃ S : Set M, IsLinearSlice G x S) ∧ ∀ x ∈ B, ∃ S : Set M, IsLinearBoundarySlice G B x S

end Definitions

namespace Collaring

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type*} [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M]

/-- **Local collars of the boundary orbit space.** Let `B ⊆ M` be invariant and let `S` be a
linear boundary slice at `x ∈ B`. Then `G(x)` has an open neighbourhood `U` in `B/G` with a collar
in `M/G` preserving the orbit structure. -/
theorem exists_local_collar_orbitSpace {B : Set M} (hBinv : ∀ (g : G), ∀ y ∈ B, g • y ∈ B)
    {x : M} (hx : x ∈ B) {S : Set M} (hS : IsLinearBoundarySlice G B x S) :
    ∃ U : Set (Quotient.mk (orbitRel G M) '' B),
      (⟨Quotient.mk _ x, x, hx, rfl⟩ : Quotient.mk (orbitRel G M) '' B) ∈ U ∧
      ∃ K : (Quotient.mk (orbitRel G M) '' B) × Ico (0 : ℝ) 1 → orbitRel.Quotient G M,
        IsCollarOn U K ∧ PreservesStructureOn (orbitStructure G) U K := by
  classical
  obtain ⟨hsl, m, ρ, e, -, he, heB⟩ := hS
  let H := stabilizer G x
  set V := EuclideanSpace ℝ (Fin m)
  set π : M → orbitRel.Quotient G M := Quotient.mk (orbitRel G M)
  have hHS : ∀ h : H, ∀ y ∈ S, (h : G) • y ∈ S := fun h y hy => hsl.smul_mem h.2 hy
  -- the part `S ∩ B` of the slice as an `H`-space
  set T₀ : SubMulAction H M := subMulActionOfSMulSubset H (S ∩ B) (by
    rintro _ ⟨g, hg, y, hy, rfl⟩
    exact ⟨hsl.smul_mem hg hy.1, hBinv g y hy.2⟩)
  have hT₀ : ∀ s : T₀, (s : M) ∈ S ∧ (s : M) ∈ B := fun s => s.2
  set sS : T₀ → S := fun s => ⟨s, (hT₀ s).1⟩
  have hsS : Continuous sS := continuous_subtype_val.subtype_mk _
  -- points of `S ∩ B` have height zero
  have he0 : ∀ s : T₀, e (sS s) = ((e (sS s)).1, ⟨0, le_rfl⟩) := fun s => by
    refine Prod.ext rfl (Subtype.ext ?_)
    have := (heB (e (sS s))).1 (by rw [e.symm_apply_apply]; exact (hT₀ s).2)
    exact this
  -- the vertical map `Ψ(s, t) = e⁻¹(e(s)₁, t)`
  set jJ : Ico (0 : ℝ) 1 → Ici (0 : ℝ) := fun t => ⟨t, t.2.1⟩
  set Ψ' : T₀ × Ico (0 : ℝ) 1 → S := fun p => e.symm ((e (sS p.1)).1, jJ p.2)
  set Ψ : T₀ × Ico (0 : ℝ) 1 → M := fun p => (Ψ' p : M)
  have hΨ'c : Continuous Ψ' := e.symm.continuous.comp
    ((continuous_fst.comp (e.continuous.comp (hsS.comp continuous_fst))).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have heΨ : ∀ p, e (Ψ' p) = ((e (sS p.1)).1, jJ p.2) := fun p => e.apply_symm_apply _
  have hΨ0 : ∀ s : T₀, Ψ (s, zeroJ) = s := fun s => by
    change ((e.symm ((e (sS s)).1, jJ zeroJ) : S) : M) = s
    have h1 : jJ zeroJ = ⟨0, le_rfl⟩ := Subtype.ext (coe_zeroJ)
    rw [h1, ← he0, e.symm_apply_apply]
  have hΨB : ∀ p, Ψ p ∈ B ↔ p.2 = zeroJ := fun p => by
    rw [show Ψ p = ((e.symm ((e (sS p.1)).1, jJ p.2) : S) : M) from rfl, heB]
    constructor
    · intro h; exact Subtype.ext (h.trans coe_zeroJ.symm)
    · intro h; rw [h]; exact coe_zeroJ
  have hΨinj : ∀ p q, Ψ p = Ψ q → p = q := fun p q hpq => by
    have h1 : Ψ' p = Ψ' q := Subtype.ext hpq
    have h2 := congrArg e h1
    rw [heΨ, heΨ] at h2
    have h3 : e (sS p.1) = e (sS q.1) := by
      rw [he0 p.1, he0 q.1, (Prod.ext_iff.1 h2).1]
    refine Prod.ext (Subtype.ext (congrArg (Subtype.val : S → M) (e.injective h3)))
      (Subtype.ext ?_)
    exact congrArg (Subtype.val : Ici (0 : ℝ) → ℝ) (Prod.ext_iff.1 h2).2
  -- equivariance under `H`
  have heS : ∀ (h : H) (s : T₀), e (sS (h • s)) = (orthogonalOp ρ h (e (sS s)).1, (e (sS s)).2) :=
    fun h s => by
      rw [eq_comm, ← e.symm_apply_eq]
      apply Subtype.ext
      rw [he h]
      simp only [Prod.mk.eta, Homeomorph.symm_apply_apply]
      rfl
  have hΨH : ∀ (h : H) (p : T₀ × Ico (0 : ℝ) 1), Ψ (h • p.1, p.2) = (h : G) • Ψ p := fun h p => by
    change ((e.symm ((e (sS (h • p.1))).1, jJ p.2) : S) : M) = _
    rw [heS, he]
  -- isotropy groups are constant along the verticals
  have hstab : ∀ (g : G) (p : T₀ × Ico (0 : ℝ) 1), g • Ψ p = Ψ p ↔ g • (p.1 : M) = p.1 := by
    intro g p
    constructor
    · intro h
      have hg : g ∈ H := hsl.mem_stabilizer (Ψ' p).2 (by rw [h]; exact (Ψ' p).2)
      have := hΨH ⟨g, hg⟩ p
      rw [h] at this
      have := congrArg (fun q : T₀ × Ico (0 : ℝ) 1 => (q.1 : M)) (hΨinj _ _ this)
      exact this
    · intro h
      have hg : g ∈ H := hsl.mem_stabilizer (hT₀ p.1).1 (by rw [h]; exact (hT₀ p.1).1)
      rw [← hΨH ⟨g, hg⟩ p]
      congr 2
      exact Subtype.ext h
  -- the map `k : (S ∩ B)/G_x × [0, 1) → M/G`
  have hq : IsOpenQuotientMap (Prod.map (Quotient.mk (orbitRel H T₀)) (id : Ico (0 : ℝ) 1 → _)) :=
    MulAction.isOpenQuotientMap_quotientMk.prodMap IsOpenQuotientMap.id
  set q := Prod.map (Quotient.mk (orbitRel H T₀)) (id : Ico (0 : ℝ) 1 → _)
  have hΨc : Continuous Ψ := continuous_subtype_val.comp hΨ'c
  have hcompat : ∀ (t : Ico (0 : ℝ) 1) (a b : T₀), orbitRel H T₀ a b →
      π (Ψ (a, t)) = π (Ψ (b, t)) := by
    intro t a b hab
    obtain ⟨h, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
    change π (Ψ (h • b, t)) = _
    rw [hΨH h (b, t)]
    exact Quotient.sound ⟨(h : G), rfl⟩
  set k : orbitRel.Quotient H T₀ × Ico (0 : ℝ) 1 → orbitRel.Quotient G M := fun p =>
    Quotient.lift (fun s => π (Ψ (s, p.2))) (hcompat p.2) p.1
  have hkq : ∀ p, k (q p) = π (Ψ p) := fun p => rfl
  have hkc : Continuous k :=
    hq.isQuotientMap.continuous_iff.2 (show Continuous (k ∘ q) from continuous_quot_mk.comp hΨc)
  have hkinj : Injective k := by
    rintro ⟨a, t⟩ ⟨b, t'⟩ hab
    induction a using Quotient.inductionOn with
    | h s =>
    induction b using Quotient.inductionOn with
    | h s' =>
    have h1 : π (Ψ (s, t)) = π (Ψ (s', t')) := hab
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h1))
    have hgH : g ∈ H := hsl.mem_stabilizer (Ψ' (s', t')).2 (by rw [hg]; exact (Ψ' (s, t)).2)
    have h2 := hΨinj _ _ ((hΨH ⟨g, hgH⟩ (s', t')).trans hg)
    rw [Prod.mk.injEq] at h2
    exact Prod.ext (Quotient.sound ⟨⟨g, hgH⟩, h2.1⟩) h2.2.symm
  -- `Ψ` is an open map into the slice
  set G₀ : V → T₀ := fun v => ⟨(e.symm (v, ⟨0, le_rfl⟩) : M), (e.symm (v, ⟨0, le_rfl⟩)).2,
    (heB _).2 rfl⟩
  have hG₀c : Continuous G₀ := (continuous_subtype_val.comp
    (e.symm.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _
  have hF₀ : IsOpenMap (fun s : T₀ => (e (sS s)).1) := IsOpenMap.of_inverse hG₀c
    (fun v => by
      change (e (e.symm (v, ⟨0, le_rfl⟩))).1 = v
      rw [e.apply_symm_apply])
    (fun s => by
      apply Subtype.ext
      change ((e.symm ((e (sS s)).1, ⟨0, le_rfl⟩) : S) : M) = s
      rw [← he0, e.symm_apply_apply])
  have hjJ : IsOpenMap jJ := by
    have hs : IsOpen (Subtype.val ⁻¹' Ico (0 : ℝ) 1 : Set (Ici (0 : ℝ))) := by
      have : (Subtype.val ⁻¹' Ico (0 : ℝ) 1 : Set (Ici (0 : ℝ))) =
          {t : Ici (0 : ℝ) | (t : ℝ) < 1} := by
        ext t
        simp [t.2.out]
      rw [this]
      exact isOpen_lt continuous_subtype_val continuous_const
    exact (IsOpenEmbedding.inclusion Ico_subset_Ici_self hs).isOpenMap
  have hΨ'o : IsOpenMap Ψ' := e.symm.isOpenMap.comp (hF₀.prodMap hjJ)
  set TS : SubMulAction H M := subMulActionOfSMulSubset H S (by
    rintro _ ⟨g, hg, y, hy, rfl⟩
    exact hsl.smul_mem hg hy)
  have hTS : IsSlice G x (TS : Set M) := hsl
  have hkopen : IsOpenMap k := by
    intro O hO
    have h1 : k '' O = π '' (Ψ '' (q ⁻¹' O)) := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨p', rfl⟩ := hq.surjective p
        exact ⟨Ψ p', ⟨p', hp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p', hp', rfl⟩, rfl⟩
        exact ⟨q p', hp', rfl⟩
    set W : Set TS := (fun y : TS => (⟨y, y.2⟩ : S)) ⁻¹' (Ψ' '' (q ⁻¹' O))
    have hW : IsOpen W := (hΨ'o _ (hO.preimage hq.continuous)).preimage
      (continuous_subtype_val.subtype_mk _)
    have h2 : Subtype.val '' W = Ψ '' (q ⁻¹' O) := by
      ext y
      constructor
      · rintro ⟨y', ⟨p, hp, hpy⟩, rfl⟩
        exact ⟨p, hp, congrArg Subtype.val hpy⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨Ψ p, (Ψ' p).2⟩, ⟨p, hp, rfl⟩, rfl⟩
    rw [h1, ← isQuotientMap_quotient_mk'.isOpen_preimage]
    change IsOpen (Quotient.mk (orbitRel G M) ⁻¹' (Quotient.mk (orbitRel G M) '' _))
    rw [preimage_image_orbitRel_mk, ← h2]
    exact hTS.isOpen_univ_smul TS hW
  have hk : IsOpenEmbedding k := .of_continuous_injective_isOpenMap hkc hkinj hkopen
  have hkB : ∀ y, k (y, zeroJ) ∈ π '' B := fun y => by
    induction y using Quotient.inductionOn with
    | h s => exact ⟨s, (hT₀ s).2, by rw [← hΨ0 s]; rfl⟩
  have hBk : ∀ p, k p ∈ π '' B → p.2 = zeroJ := by
    rintro ⟨y, t⟩ ⟨b, hb, hbk⟩
    induction y using Quotient.inductionOn with
    | h s =>
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hbk))
    refine (hΨB (s, t)).1 ?_
    have : Ψ (s, t) = g⁻¹ • b := by rw [← hg, inv_smul_smul]
    rw [this]
    exact hBinv g⁻¹ b hb
  obtain ⟨U, hU, K, hK, hKk⟩ := exists_isCollarOn_of_isOpenEmbedding hk hkB hBk
  set x₀ : T₀ := ⟨x, hsl.mem, hx⟩
  refine ⟨U, ?_, K, hK, fun p hp => ?_⟩
  · convert hU (Quotient.mk _ x₀) using 1
    exact Subtype.ext (congrArg π (hΨ0 x₀)).symm
  · obtain ⟨y, hKp, hp1⟩ := hKk p hp
    rw [hKp, hp1]
    induction y using Quotient.inductionOn with
    | h s =>
    change orbitTypeOf G (Ψ (s, p.2)) = orbitTypeOf G (Ψ (s, zeroJ))
    rw [orbitTypeOf, orbitTypeOf]
    congr 1
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, hstab g (s, p.2), hstab g (s, zeroJ)]

end Collaring

end TopComb
