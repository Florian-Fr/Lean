module

public import TopComb.ElementaryAbelianIndex.InducedModules
public import Mathlib.RepresentationTheory.Induced
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index

/-!
# Permuted summands and induced representations

For a finite group `G` the representations that are finite direct sums of submodules permuted by `G`
without a fixed summand are the finite direct sums of representations induced from proper subgroups
of `G` (`TopComb.isProperlyInduced_iff_exists_ind`). Here `Representation.ind` is induction along
the inclusion of a subgroup `H`; its module is spanned by the elements `h ⊗ a`, `h ∈ G`, and the
summands are given by the cosets of `h⁻¹`.

References: K. S. Brown, *Cohomology of Groups*, Section III.5; P. V. M. Blagojević, W. Lück,
G. M. Ziegler, *Equivariant topology of configuration spaces*, J. Topology 8 (2015), Section 4.
-/

@[expose] public section

noncomputable section

open Representation MulAction

namespace TopComb

universe u v

variable {k : Type v} [CommRing k] {G : Type} [Group G]

theorem representation_apply_apply {M : Type*} [AddCommGroup M] [Module k M]
    (ρ : Representation k G M) (g h : G) (m : M) : ρ g (ρ h m) = ρ (g * h) m := by
  rw [map_mul]
  rfl

/-! ### The summands of an induced representation -/

section Ind

variable {H : Subgroup G} {A : Type u} [AddCommGroup A] [Module k A] (σ : Representation k H A)

theorem indV_mk_smul (h : H) (g : G) (a : A) :
    IndV.mk H.subtype σ (h * g) (σ h a) = IndV.mk H.subtype σ g a := by
  have h₁ := Coinvariants.mk_self_apply (tprod ((leftRegular k G).comp H.subtype) σ) h
    (TensorProduct.tmul k (MonoidAlgebra.single g 1) a)
  refine Eq.trans ?_ h₁
  simp [IndV.mk]

/-- Two linear maps on an induced representation agree if they agree on the elements `h ⊗ a`. -/
theorem indV_induction {P : IndV H.subtype σ → Prop} (h : ∀ g a, P (IndV.mk H.subtype σ g a))
    (h₀ : P 0) (h₁ : ∀ x y, P x → P y → P (x + y)) (x : IndV H.subtype σ) : P x := by
  have hs : Submodule.span k {x | ∃ g a, IndV.mk H.subtype σ g a = x} = ⊤ := by
    let S := Submodule.span k {x | ∃ g a, IndV.mk H.subtype σ g a = x}
    have h₂ : S.mkQ = 0 := IndV.hom_ext _ _ fun g ↦ LinearMap.ext fun a ↦
      (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span ⟨g, a, rfl⟩)
    exact (Submodule.ker_mkQ S).symm.trans (h₂ ▸ LinearMap.ker_zero)
  have hx : x ∈ Submodule.span k {x | ∃ g a, IndV.mk H.subtype σ g a = x} := hs ▸ trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨g, a, rfl⟩ := hx; exact h g a
  | zero => exact h₀
  | add x y _ _ hx hy => exact h₁ x y hx hy
  | smul r x hx' hx =>
    clear hx
    induction hx' using Submodule.span_induction generalizing r with
    | mem x hx => obtain ⟨g, a, rfl⟩ := hx; rw [← map_smul]; exact h g _
    | zero => rw [smul_zero]; exact h₀
    | add x y _ _ hx hy => rw [smul_add]; exact h₁ _ _ (hx r) (hy r)
    | smul r' x _ hx => rw [smul_smul]; exact hx _

/-- The linear map on an induced representation given by linear maps `f g : A → B`, `g ∈ G`, with
`f (h g) (h a) = f g a` for `h ∈ H`. -/
def indDesc {B : Type*} [AddCommGroup B] [Module k B] (f : G → A →ₗ[k] B)
    (hf : ∀ (h : H) g a, f (h * g) (σ h a) = f g a) : IndV H.subtype σ →ₗ[k] B :=
  Coinvariants.lift _ (TensorProduct.lift ((Finsupp.lift (A →ₗ[k] B) k G f) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)) fun h ↦ TensorProduct.ext <|
      MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring <| LinearMap.ext fun a ↦ by
        simpa using hf h g a

theorem indDesc_mk {B : Type*} [AddCommGroup B] [Module k B] (f : G → A →ₗ[k] B)
    (hf : ∀ (h : H) g a, f (h * g) (σ h a) = f g a) (g : G) (a : A) :
    indDesc σ f hf (IndV.mk H.subtype σ g a) = f g a := by
  simp [indDesc, IndV.mk]

open scoped Classical in
/-- The projections of an induced representation onto the summands given by the cosets of `H`. -/
def indProjections [Fintype (G ⧸ H)] : PermutedProjections (ind H.subtype σ) (G ⧸ H) where
  proj c := indDesc σ (fun g ↦ if (QuotientGroup.mk g⁻¹ : G ⧸ H) = c then IndV.mk H.subtype σ g
    else 0) fun h g a ↦ by
      have h₁ : (QuotientGroup.mk (h.1 * g)⁻¹ : G ⧸ H) = QuotientGroup.mk g⁻¹ :=
        QuotientGroup.eq.2 (by simp)
      rw [h₁]
      split_ifs
      · exact indV_mk_smul σ h g a
      · rfl
  sum_proj x := by
    induction x using indV_induction with
    | h g a =>
      refine (Finset.sum_eq_single (QuotientGroup.mk g⁻¹ : G ⧸ H) (fun c _ hc ↦ ?_)
        fun h ↦ (h (Finset.mem_univ _)).elim).trans ?_
      · rw [indDesc_mk, ite_eq_right hc.symm, LinearMap.zero_apply]
      · rw [indDesc_mk, ite_eq_left rfl]
    | h₀ => simp
    | h₁ x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
  proj_proj c x := by
    induction x using indV_induction with
    | h g a =>
      rw [indDesc_mk]
      split_ifs with h
      · rw [indDesc_mk, ite_eq_left h]
      · rw [LinearMap.zero_apply, map_zero]
    | h₀ => simp
    | h₁ x y hx hy => simp only [map_add, hx, hy]
  proj_proj_of_ne c c' x hc := by
    induction x using indV_induction with
    | h g a =>
      rw [indDesc_mk]
      split_ifs with h
      · rw [indDesc_mk, ite_eq_right fun h' ↦ hc (h'.symm.trans h), LinearMap.zero_apply]
      · rw [LinearMap.zero_apply, map_zero]
    | h₀ => simp
    | h₁ x y hx hy => simp only [map_add, hx, hy, add_zero]
  proj_smul g₀ c x := by
    induction x using indV_induction with
    | h g a =>
      have h₁ : (QuotientGroup.mk (g * g₀⁻¹)⁻¹ : G ⧸ H) = g₀ • c ↔ QuotientGroup.mk g⁻¹ = c := by
        rw [mul_inv_rev, inv_inv]
        exact (MulAction.injective g₀).eq_iff (a := (QuotientGroup.mk g⁻¹ : G ⧸ H))
      rw [ind_mk, indDesc_mk, indDesc_mk]
      by_cases h : (QuotientGroup.mk g⁻¹ : G ⧸ H) = c
      · rw [ite_eq_left (h₁.2 h), ite_eq_left h, ind_mk]
      · rw [ite_eq_right (mt h₁.1 h), ite_eq_right h, LinearMap.zero_apply]
        exact (map_zero _).symm
    | h₀ => simp
    | h₁ x y hx hy => simp only [map_add, hx, hy]

/-- A representation induced from a proper subgroup of finite index is a direct sum of submodules
permuted by `G` without a fixed summand. -/
theorem isProperlyInduced_ind [H.FiniteIndex] (hH : H ≠ ⊤) :
    IsProperlyInduced (ind H.subtype σ) := by
  have := Fintype.ofFinite (G ⧸ H)
  refine (indProjections σ).isProperlyInduced fun c ↦ ?_
  by_contra! hc
  refine hH (Subgroup.eq_top_iff' H |>.2 fun g ↦ ?_)
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective c
  have h := (hc (g₀ * g * g₀⁻¹)).symm
  rw [Quotient.smul_mk, QuotientGroup.eq] at h
  simpa [mul_assoc] using h

end Ind

/-! ### Permuted summands as an induced representation -/

section Orbits

variable {M : Type u} [AddCommGroup M] [Module k M] {ρ : Representation k G M} {ι : Type}
  [Fintype ι] [MulAction G ι] (P : PermutedProjections ρ ι)

namespace PermutedProjections

theorem smul_mem_range (i : ι) (h : stabilizer G i) (m : (P.proj i).range) :
    ρ h.1 m.1 ∈ (P.proj i).range := by
  obtain ⟨_, m, rfl⟩ := m
  refine ⟨ρ h.1 m, ?_⟩
  have h₁ := P.proj_smul h.1 i m
  rwa [h.2] at h₁

/-- The representation of the stabilizer of an index on the summand. -/
def stabilizerRep (i : ι) : Representation k (stabilizer G i) (P.proj i).range where
  toFun h := (ρ h.1).restrict fun m hm ↦ P.smul_mem_range i h ⟨m, hm⟩
  map_one' := LinearMap.ext fun m ↦ Subtype.ext (by simp)
  map_mul' g h := LinearMap.ext fun m ↦ Subtype.ext (by simp)

theorem coe_stabilizerRep (i : ι) (h : stabilizer G i) (m : (P.proj i).range) :
    (P.stabilizerRep i h m).1 = ρ h.1 m.1 := rfl

/-- The map from the representation induced from the stabilizer of an index. -/
def fromInd (i : ι) : IndV (stabilizer G i).subtype (P.stabilizerRep i) →ₗ[k] M :=
  indDesc _ (fun g ↦ ρ g⁻¹ ∘ₗ (P.proj i).range.subtype) fun h g a ↦ by
    change ρ (h.1 * g)⁻¹ (ρ h.1 a.1) = ρ g⁻¹ a.1
    rw [representation_apply_apply]
    simp

theorem fromInd_mk (i : ι) (g : G) (a : (P.proj i).range) :
    P.fromInd i (IndV.mk _ _ g a) = ρ g⁻¹ a.1 := indDesc_mk _ _ _ g a

/-- The map to the representation induced from the stabilizer of an index `i`, corresponding to the
summand with index `g i`. -/
def toInd (i : ι) (g : G) : M →ₗ[k] IndV (stabilizer G i).subtype (P.stabilizerRep i) :=
  IndV.mk _ _ g⁻¹ ∘ₗ (P.proj i).rangeRestrict ∘ₗ ρ g⁻¹

theorem toInd_congr (i : ι) {g g' : G} (h : g • i = g' • i) : P.toInd i g = P.toInd i g' := by
  refine LinearMap.ext fun m ↦ ?_
  let s : stabilizer G i := ⟨g⁻¹ * g', by rw [mem_stabilizer_iff, mul_smul, ← h, inv_smul_smul]⟩
  have h₁ : (P.proj i).rangeRestrict (ρ g⁻¹ m) =
      P.stabilizerRep i s ((P.proj i).rangeRestrict (ρ g'⁻¹ m)) := by
    refine Subtype.ext ?_
    change P.proj i (ρ g⁻¹ m) = ρ (g⁻¹ * g') (P.proj i (ρ g'⁻¹ m))
    have h₂ : (g⁻¹ * g') • i = i := s.2
    rw [← P.proj_smul, h₂, representation_apply_apply, mul_assoc, mul_inv_cancel, mul_one]
  have h₃ : g⁻¹ = s.1 * g'⁻¹ := by simp [s]
  change IndV.mk _ _ g⁻¹ ((P.proj i).rangeRestrict (ρ g⁻¹ m)) = IndV.mk _ _ g'⁻¹ _
  rw [h₁, h₃]
  exact indV_mk_smul _ s _ _

theorem fromInd_toInd (i : ι) (g : G) (m : M) : P.fromInd i (P.toInd i g m) = P.proj (g • i) m := by
  refine (P.fromInd_mk i g⁻¹ _).trans ?_
  change ρ g⁻¹⁻¹ (P.proj i (ρ g⁻¹ m)) = _
  rw [inv_inv, ← P.proj_smul, representation_apply_apply, mul_inv_cancel, map_one]
  rfl

/-- The representative of an orbit. -/
def orbitRep (ω : orbitRel.Quotient G ι) : ι := Quotient.out ω

omit [Fintype ι] in
theorem exists_smul_orbitRep (i : ι) : ∃ g : G, g • orbitRep (G := G) (Quotient.mk _ i) = i :=
  Quotient.exact (s := orbitRel G ι) (Quotient.out_eq (Quotient.mk _ i)).symm

/-- The representations induced from the stabilizers of the representatives of the orbits. -/
abbrev OrbitInd (ω : orbitRel.Quotient G ι) : Type _ :=
  IndV (stabilizer G (orbitRep ω)).subtype (P.stabilizerRep (orbitRep ω))

section

variable [DecidableEq (orbitRel.Quotient G ι)]

/-- The map from the direct sum of the representations induced from the stabilizers. -/
def fromSum : DirectSum (orbitRel.Quotient G ι) P.OrbitInd →ₗ[k] M :=
  DirectSum.toModule k _ M fun ω ↦ P.fromInd (orbitRep ω)

theorem fromSum_lof (ω : orbitRel.Quotient G ι) (x : P.OrbitInd ω) :
    P.fromSum (DirectSum.lof k _ P.OrbitInd ω x) = P.fromInd (orbitRep ω) x :=
  DirectSum.toModule_lof k ω x

/-- The class of the orbit of an index. -/
def orbitClass (i : ι) : orbitRel.Quotient G ι := Quotient.mk _ i

/-- The map to the direct sum of the representations induced from the stabilizers, on the summand
with index `i`. -/
def toSummand (i : ι) : M →ₗ[k] DirectSum (orbitRel.Quotient G ι) P.OrbitInd :=
  DirectSum.lof k _ P.OrbitInd (orbitClass i) ∘ₗ
    P.toInd (orbitRep (orbitClass i)) (exists_smul_orbitRep (G := G) i).choose

theorem toSummand_smul (ω : orbitRel.Quotient G ι) (g : G) (m : M) :
    P.toSummand (g • orbitRep ω) m =
      DirectSum.lof k _ P.OrbitInd ω (P.toInd (orbitRep ω) g m) := by
  have h₁ : orbitClass (G := G) (g • orbitRep ω) = ω :=
    (Quotient.sound (s := orbitRel G ι) ⟨g, rfl⟩).trans (Quotient.out_eq ω)
  have h₂ : (exists_smul_orbitRep (G := G) (g • orbitRep ω)).choose •
      orbitRep (orbitClass (g • orbitRep ω)) = g • orbitRep ω :=
    (exists_smul_orbitRep (G := G) (g • orbitRep ω)).choose_spec
  change DirectSum.lof k _ P.OrbitInd (orbitClass (G := G) (g • orbitRep ω)) (P.toInd _ _ m) = _
  generalize (exists_smul_orbitRep (G := G) (g • orbitRep ω)).choose = g' at h₂ ⊢
  generalize orbitClass (G := G) (g • orbitRep ω) = ω' at h₁ h₂ ⊢
  subst h₁
  rw [P.toInd_congr _ h₂]

theorem fromSum_toSummand (i : ι) (m : M) : P.fromSum (P.toSummand i m) = P.proj i m := by
  refine (P.fromSum_lof _ _).trans ((P.fromInd_toInd _ _ m).trans ?_)
  exact congrArg (P.proj · m) (exists_smul_orbitRep (G := G) i).choose_spec

theorem toSummand_eq_zero {i : ι} {m : M} (h : P.proj i m = 0) : P.toSummand i m = 0 := by
  have h₁ := (exists_smul_orbitRep (G := G) i).choose_spec
  change DirectSum.lof k _ P.OrbitInd (orbitClass i) (IndV.mk _ _ _
    ((P.proj _).rangeRestrict (ρ (exists_smul_orbitRep (G := G) i).choose⁻¹ m))) = 0
  generalize (exists_smul_orbitRep (G := G) i).choose = γ at h₁ ⊢
  have h₂ : (P.proj (orbitRep (G := G) (orbitClass i))).rangeRestrict (ρ γ⁻¹ m) = 0 := by
    refine Subtype.ext ?_
    have h₃ : orbitRep (G := G) (orbitClass i) = γ⁻¹ • i := eq_inv_smul_iff.2 h₁
    change P.proj (orbitRep (G := G) (orbitClass i)) (ρ γ⁻¹ m) = 0
    rw [h₃, P.proj_smul, h, map_zero]
  rw [h₂, map_zero, map_zero]

theorem sum_toSummand_fromSum_mk (ω : orbitRel.Quotient G ι) (g : G)
    (a : (P.proj (orbitRep ω)).range) :
    ∑ i, P.toSummand i (P.fromSum (DirectSum.lof k _ P.OrbitInd ω (IndV.mk _ _ g a))) =
      DirectSum.lof k _ P.OrbitInd ω (IndV.mk _ _ g a) := by
  rw [fromSum_lof, fromInd_mk]
  obtain ⟨_, m, rfl⟩ := a
  have h₃ : ρ g⁻¹ (P.proj (orbitRep ω) m) = P.proj (g⁻¹ • orbitRep ω) (ρ g⁻¹ m) :=
    (P.proj_smul _ _ _).symm
  refine (Finset.sum_eq_single (g⁻¹ • orbitRep ω) (fun i _ hi ↦ P.toSummand_eq_zero ?_)
    fun h ↦ (h (Finset.mem_univ _)).elim).trans ((P.toSummand_smul ω g⁻¹ _).trans ?_)
  · rw [h₃, P.proj_proj_of_ne _ _ _ hi]
  · have h₄ : (P.proj (orbitRep ω)).rangeRestrict (ρ g⁻¹⁻¹ (ρ g⁻¹ (P.proj (orbitRep ω) m))) =
        ⟨P.proj (orbitRep ω) m, m, rfl⟩ := by
      rw [representation_apply_apply, inv_inv, mul_inv_cancel, map_one]
      exact Subtype.ext (P.proj_proj _ _)
    have h₅ : P.toInd (orbitRep ω) g⁻¹ (ρ g⁻¹ (P.proj (orbitRep ω) m)) =
        IndV.mk (stabilizer G (orbitRep ω)).subtype (P.stabilizerRep (orbitRep ω)) g
          ⟨P.proj (orbitRep ω) m, m, rfl⟩ := by
      rw [← h₄]
      exact congrArg (fun x ↦ IndV.mk (stabilizer G (orbitRep ω)).subtype
        (P.stabilizerRep (orbitRep ω)) x _) (inv_inv g)
    exact congrArg (DirectSum.lof k _ P.OrbitInd ω) h₅

theorem fromSum_directSum (g : G) (x : DirectSum (orbitRel.Quotient G ι) P.OrbitInd) :
    P.fromSum (Representation.directSum (fun ω : orbitRel.Quotient G ι ↦
      ind (stabilizer G (orbitRep ω)).subtype (P.stabilizerRep (orbitRep ω))) g x) =
        ρ g (P.fromSum x) := by
  let T := Representation.directSum (fun ω : orbitRel.Quotient G ι ↦
      ind (stabilizer G (orbitRep ω)).subtype (P.stabilizerRep (orbitRep ω))) g
  refine LinearMap.congr_fun (f := P.fromSum ∘ₗ T) (g := ρ g ∘ₗ P.fromSum) ?_ x
  refine DirectSum.linearMap_ext k fun ω ↦ IndV.hom_ext _ _ fun g' ↦ LinearMap.ext fun a ↦ ?_
  change P.fromSum (DirectSum.lmap _ (DirectSum.lof k _ P.OrbitInd ω (IndV.mk _ _ g' a))) =
    ρ g (P.fromSum (DirectSum.lof k _ P.OrbitInd ω (IndV.mk _ _ g' a)))
  rw [DirectSum.lmap_lof, fromSum_lof, fromSum_lof, P.fromInd_mk, ind_mk, P.fromInd_mk,
    representation_apply_apply, mul_inv_rev, inv_inv]

/-- **A representation with permuted summands** is the direct sum over the orbits of the index set
of the representations induced from the stabilizers. -/
def sumEquiv : DirectSum (orbitRel.Quotient G ι) P.OrbitInd ≃ₗ[k] M :=
  LinearEquiv.ofLinearMap P.fromSum (∑ i, P.toSummand i)
    (LinearMap.ext fun m ↦ by
      rw [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      exact (Finset.sum_congr rfl fun i _ ↦ P.fromSum_toSummand i m).trans (P.sum_proj m))
    (DirectSum.linearMap_ext k fun ω ↦ IndV.hom_ext _ _ fun g ↦ LinearMap.ext fun a ↦
      (LinearMap.sum_apply _ _ _).trans (P.sum_toSummand_fromSum_mk ω g a))

end

end PermutedProjections

end Orbits

/-- **Permuted summands and induced representations.** For a finite group `G` a representation is a
finite direct sum of submodules permuted by `G` without a fixed summand if and only if it is
isomorphic to a finite direct sum of representations `Ind_H^G A` for proper subgroups `H`. -/
theorem isProperlyInduced_iff_exists_ind [Finite G] {M : Type u} [AddCommGroup M] [Module k M]
    {ρ : Representation k G M} : IsProperlyInduced ρ ↔
      ∃ (J : Type) (_ : Finite J) (_ : DecidableEq J) (H : J → Subgroup G) (A : J → Type u)
        (_ : ∀ j, AddCommGroup (A j)) (_ : ∀ j, Module k (A j))
        (σ : ∀ j, Representation k (H j) (A j)), (∀ j, H j ≠ ⊤) ∧
          ∃ e : (DirectSum J fun j ↦ IndV (H j).subtype (σ j)) ≃ₗ[k] M,
            ∀ g x, e (Representation.directSum (fun j ↦ ind (H j).subtype (σ j)) g x) =
              ρ g (e x) := by
  classical
  constructor
  · intro h
    obtain ⟨ι, _, _, P, hf⟩ := h.exists_projections
    refine ⟨orbitRel.Quotient G ι, Quotient.finite _, inferInstance, _, _, _, _, _, fun ω hω ↦ ?_,
      P.sumEquiv, P.fromSum_directSum⟩
    obtain ⟨g, hg⟩ := hf (PermutedProjections.orbitRep ω)
    exact hg (mem_stabilizer_iff.1 (hω ▸ Subgroup.mem_top g))
  · rintro ⟨J, _, _, H, A, _, _, σ, hH, e, he⟩
    exact (IsProperlyInduced.directSum fun j ↦ isProperlyInduced_ind (σ j) (hH j)).congr e he

end TopComb
