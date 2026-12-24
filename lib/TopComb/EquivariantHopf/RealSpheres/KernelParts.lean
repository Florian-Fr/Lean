module

public import TopComb.EquivariantHomotopy.HomotopyRep.GHomotopyEquivalence
public import TopComb.EquivariantHopf.RealSpheres.CharacterCoordinates
public import TopComb.EquivariantHopf.RepresentationSpheres.SphereDegrees

/-!
# The summands of an orthogonal representation by kernels

Let `V` be a finite-dimensional real orthogonal representation of a commutative group `G`. For a
subgroup `H` let `V(H)` be the sum of the irreducible submodules with kernel `H`
(`TopComb.RealRep.kernelPart`), and for a set `S` of subgroups let `V(S)` be the sum of the
irreducible submodules with kernel in `S` (`TopComb.RealRep.kernelSum`). For disjoint `S` and `T`
the space `V(S ∪ T)` is the orthogonal sum of `V(S)` and `V(T)`, and its unit sphere is the join of
the unit spheres of `V(S)` and `V(T)`.

* `TopComb.RealRep.IsCoordinates.mem_kernelSum_iff`: the subspaces `V(S)` in coordinates;
* `TopComb.RealRep.gHomotopyEquivalent_join`: the unit sphere of `V(S ∪ T)` as a join;
* `TopComb.RealRep.gHomotopyEquivalent_of_kernelPart`: if `S(V(H)) ≃ S(W(H))` for all `H`, then
  `S(V) ≃ S(W)`;
* `TopComb.RealRep.finrank_kernelPart_eq`: if `S(V) ≃ S(W)`, then `V(H)` and `W(H)` have the same
  dimension for all `H`.
-/

@[expose] public section

noncomputable section

open Module Metric MulAction
open scoped InnerProductSpace

namespace TopComb.RealRep

section Definitions

variable {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* (V ≃ₗᵢ[ℝ] V))

/-- The kernel of the representation on a subspace `U`: the elements which fix all `v ∈ U`. -/
def kernelOn (U : Submodule ℝ V) : Subgroup G where
  carrier := {g | ∀ v ∈ U, ρ g v = v}
  one_mem' v _ := by rw [map_one]; rfl
  mul_mem' {g h} hg hh v hv := by
    rw [map_mul]
    exact (congrArg (ρ g) (hh v hv)).trans (hg v hv)
  inv_mem' {g} hg v hv := by
    rw [map_inv]
    exact (ρ g).symm_apply_eq.2 (hg v hv).symm

/-- The sum `V(S)` of the irreducible submodules of `V` whose kernel belongs to `S`. -/
def kernelSum (S : Set (Subgroup G)) : Submodule ℝ V :=
  sSup {U | IsIrreducibleSubspace ρ U ∧ kernelOn ρ U ∈ S}

/-- The sum `V(H)` of the irreducible submodules of `V` with kernel `H`. -/
abbrev kernelPart (H : Subgroup G) : Submodule ℝ V := kernelSum ρ {H}

theorem map_mem_kernelSum (S : Set (Subgroup G)) (g : G) :
    ∀ v ∈ kernelSum ρ S, ρ g v ∈ kernelSum ρ S :=
  show kernelSum ρ S ≤ (kernelSum ρ S).comap ((ρ g).toLinearEquiv : V →ₗ[ℝ] V) from
    sSup_le fun U hU v hv ↦
      (le_sSup hU : U ≤ kernelSum ρ S) (hU.1.invariant g v hv)

/-- The unit sphere of `V(S)`. -/
abbrev SumSphere (S : Set (Subgroup G)) : Type _ :=
  RepSphere (subRep ρ (kernelSum ρ S) (map_mem_kernelSum ρ S))

/-- The unit sphere of `V(H)`. -/
abbrev PartSphere (H : Subgroup G) : Type _ := SumSphere ρ {H}

/-- Characters `χⱼ` and an isometric embedding `e : V → ℂᴶ` as in `exists_coordinates`. -/
structure IsCoordinates {J : Type} [Fintype J] (χ : J → G →* Circle)
    (e : V →ₗᵢ[ℝ] EuclideanSpace ℂ J) : Prop where
  map : ∀ g v j, e (ρ g v) j = χ j g * e v j
  mem_range : ∀ z, z ∈ Set.range e ↔ ∀ j, (∀ g, χ j g ^ 2 = 1) → (z j).im = 0

end Definitions

/-! ### Coordinates -/

namespace IsCoordinates

variable {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {J : Type} [Fintype J] {χ : J → G →* Circle}
  {e : V →ₗᵢ[ℝ] EuclideanSpace ℂ J}

theorem ext {v w : V} (h : ∀ j, e v j = e w j) : v = w := e.injective (PiLp.ext h)

variable (C : IsCoordinates ρ χ e)

include C

/-- The coordinates with indices in a given set are the coordinates of a vector. -/
theorem exists_truncation (p : J → Prop) (v : V) :
    ∃ w, (∀ j, p j → e w j = e v j) ∧ ∀ j, ¬p j → e w j = 0 := by
  classical
  obtain ⟨w, hw⟩ := (C.mem_range (WithLp.toLp 2 fun j ↦ if p j then e v j else 0)).2 fun j hj ↦ by
    change (if p j then e v j else 0).im = 0
    split_ifs
    exacts [(C.mem_range _).1 ⟨v, rfl⟩ j hj, rfl]
  have h (j) : e w j = if p j then e v j else 0 := by rw [hw]
  exact ⟨w, fun j hj ↦ (h j).trans (ite_eq_left hj), fun j hj ↦ (h j).trans (ite_eq_right hj)⟩

/-- The kernel of an irreducible submodule is the kernel of each character `χⱼ` for which the
`j`-th coordinate is not zero on the submodule. -/
theorem kernelOn_eq {U : Submodule ℝ V} (hU : IsIrreducibleSubspace ρ U) {v : V} (hv : v ∈ U)
    {j : J} (hj : e v j ≠ 0) : kernelOn ρ U = (χ j).ker := by
  let U' : Submodule ℝ V :=
    { carrier := {w | w ∈ U ∧ e w j = 0}
      zero_mem' := ⟨U.zero_mem, by rw [map_zero]; rfl⟩
      add_mem' := fun ha hb ↦ ⟨U.add_mem ha.1 hb.1, by
        rw [map_add, PiLp.add_apply, ha.2, hb.2, add_zero]⟩
      smul_mem' := fun c w hw ↦ ⟨U.smul_mem c hw.1, by
        rw [map_smul, PiLp.smul_apply, hw.2, smul_zero]⟩ }
  have h1 : U' = ⊥ := (hU.eq_bot_or U' (fun _ h ↦ h.1) fun g w hw ↦
    ⟨hU.invariant g w hw.1, by rw [C.map, hw.2, mul_zero]⟩).resolve_right
      fun h ↦ hj (h.ge hv).2
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    refine Circle.ext (mul_right_cancel₀ hj ?_)
    rw [← C.map, hg v hv, Circle.coe_one, one_mul]
  · intro hg w hw
    refine sub_eq_zero.1 ((Submodule.eq_bot_iff _).1 h1 _
      ⟨U.sub_mem (hU.invariant g w hw) hw, ?_⟩)
    rw [map_sub, PiLp.sub_apply, C.map, hg, Circle.coe_one, one_mul, sub_self]

/-- The vectors whose only nonzero coordinate has the index `j` form an irreducible submodule. -/
theorem exists_isIrreducibleSubspace {v : V} {j : J} (hj : e v j ≠ 0)
    (hv : ∀ i, i ≠ j → e v i = 0) :
    ∃ U, IsIrreducibleSubspace ρ U ∧ v ∈ U := by
  let U : Submodule ℝ V :=
    { carrier := {w | ∀ i, i ≠ j → e w i = 0}
      zero_mem' := fun i _ ↦ by rw [map_zero]; rfl
      add_mem' := fun ha hb i hi ↦ by
        rw [map_add, PiLp.add_apply, ha i hi, hb i hi, add_zero]
      smul_mem' := fun c w hw i hi ↦ by
        rw [map_smul, PiLp.smul_apply, hw i hi, smul_zero] }
  have hv0 : v ≠ 0 := fun h ↦ hj (by rw [h, map_zero]; rfl)
  refine ⟨U, ⟨fun g w hw i hi ↦ by rw [C.map, hw i hi, mul_zero],
    fun h ↦ hv0 ((Submodule.eq_bot_iff _).1 h v hv), fun U' hU' hi ↦ or_iff_not_imp_left.2
      fun h0 ↦ le_antisymm hU' fun x hx ↦ ?_⟩, hv⟩
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 h0
  have hz : e w j ≠ 0 := fun h ↦ hw0 (ext (e := e) fun i ↦ by
    rw [map_zero]
    by_cases hij : i = j
    · rw [hij, h]; rfl
    · exact hU' hw i hij)
  -- `e x j` is a real combination of `e w j` and `χⱼ(g) e w j`
  obtain ⟨p, q, g, hpq⟩ : ∃ (p q : ℝ) (g : G), e x j = p * e w j + q * (χ j g * e w j) := by
    by_cases hs : ∀ g, χ j g ^ 2 = 1
    · refine ⟨(e x j).re / (e w j).re, 0, 1, ?_⟩
      have h1 := (C.mem_range _).1 ⟨x, rfl⟩ j hs
      have h2 := (C.mem_range _).1 ⟨w, rfl⟩ j hs
      have h3 : (e w j).re ≠ 0 := fun h ↦ hz (Complex.ext h h2)
      rw [Complex.ofReal_zero, zero_mul, add_zero]
      refine Complex.ext ?_ ?_
      · rw [Complex.re_ofReal_mul, div_mul_cancel₀ _ h3]
      · rw [Complex.im_ofReal_mul, h1, h2, mul_zero]
    · push Not at hs
      obtain ⟨g, hg⟩ := hs
      let c : ℂ := χ j g
      have hn : c.re * c.re + c.im * c.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
      have hc : c.im ≠ 0 := fun h ↦ hg (Circle.ext (by
        rw [Circle.coe_pow, Circle.coe_one]
        change c ^ 2 = 1
        rw [h, mul_zero, add_zero] at hn
        refine Complex.ext ?_ ?_
        · rw [sq, Complex.mul_re, h, mul_zero, sub_zero, hn, Complex.one_re]
        · rw [sq, Complex.mul_im, h, mul_zero, zero_mul, add_zero, Complex.one_im]))
      let t := e x j / e w j
      refine ⟨t.re - t.im / c.im * c.re, t.im / c.im, g, ?_⟩
      have ht : t = ((t.re - t.im / c.im * c.re : ℝ) : ℂ) + ((t.im / c.im : ℝ) : ℂ) * c := by
        refine Complex.ext ?_ ?_
        · rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, sub_add_cancel]
        · rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add,
            div_mul_cancel₀ _ hc]
      rw [← mul_assoc, ← add_mul]
      exact (div_eq_iff hz).1 ht
  have h1 : x = p • w + q • ρ g w := ext (e := e) fun i ↦ by
    rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, C.map]
    by_cases hij : i = j
    · rw [hij, hpq, Complex.real_smul, Complex.real_smul]
    · rw [hx i hij, hU' hw i hij, mul_zero, smul_zero, smul_zero, add_zero]
  rw [h1]
  exact U'.add_mem (U'.smul_mem _ hw) (U'.smul_mem _ (hi g w hw))

/-- **The subspaces `V(S)` in coordinates**: a vector belongs to `V(S)` if and only if its
coordinates with `ker χⱼ ∉ S` are zero. -/
theorem mem_kernelSum_iff {S : Set (Subgroup G)} {v : V} :
    v ∈ kernelSum ρ S ↔ ∀ j, (χ j).ker ∉ S → e v j = 0 := by
  classical
  let U : Submodule ℝ V :=
    { carrier := {w | ∀ j, (χ j).ker ∉ S → e w j = 0}
      zero_mem' := fun i _ ↦ by rw [map_zero]; rfl
      add_mem' := fun ha hb i hi ↦ by
        rw [map_add, PiLp.add_apply, ha i hi, hb i hi, add_zero]
      smul_mem' := fun c w hw i hi ↦ by
        rw [map_smul, PiLp.smul_apply, hw i hi, smul_zero] }
  refine ⟨fun h ↦ (sSup_le fun U' hU' w hw j hj ↦ ?_ : kernelSum ρ S ≤ U) h, fun h ↦ ?_⟩
  · by_contra h0
    exact hj (C.kernelOn_eq hU'.1 hw h0 ▸ hU'.2)
  · choose w hw hw' using fun j ↦ C.exists_truncation (· = j) v
    have h1 : v = ∑ j, w j := ext (e := e) fun i ↦ by
      rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i
        (fun j _ hj ↦ hw' j i hj.symm) fun hi ↦ (hi (Finset.mem_univ i)).elim]
      exact (hw i i rfl).symm
    rw [h1]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : e (w j) j = 0
    · have h2 : w j = 0 := ext (e := e) fun i ↦ by
        rw [map_zero]
        by_cases hij : i = j
        · rw [hij, hj]; rfl
        · exact hw' j i hij
      rw [h2]
      exact Submodule.zero_mem _
    · obtain ⟨U', hU', hwU⟩ := C.exists_isIrreducibleSubspace hj (hw' j)
      refine (le_sSup (a := U') ⟨hU', ?_⟩ : U' ≤ kernelSum ρ S) hwU
      rw [C.kernelOn_eq hU' hwU hj]
      by_contra h2
      exact hj ((hw j j rfl).trans (h j h2))

theorem kernelSum_univ : kernelSum ρ Set.univ = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ C.mem_kernelSum_iff.2 fun _ h ↦ (h trivial).elim

/-- The fixed space of `H` is the sum of the `V(L)` with `H ⊆ L`. -/
theorem mem_kernelSum_Ici_iff {H : Subgroup G} {v : V} :
    v ∈ kernelSum ρ (Set.Ici H) ↔ ∀ g ∈ H, ρ g v = v := by
  rw [C.mem_kernelSum_iff]
  constructor
  · intro h g hg
    refine ext (e := e) fun j ↦ ?_
    rw [C.map]
    by_cases hj : (χ j).ker ∈ Set.Ici H
    · rw [show χ j g = 1 from hj hg, Circle.coe_one, one_mul]
    · rw [h j hj, mul_zero]
  · intro h j hj
    obtain ⟨g, hg, hgj⟩ := Set.not_subset.1 hj
    by_contra h0
    refine hgj (Circle.ext (mul_right_cancel₀ h0 ?_))
    rw [← C.map, h g hg, Circle.coe_one, one_mul]

/-- For disjoint `S` and `T` the subspaces `V(S)` and `V(T)` are orthogonal. -/
theorem inner_eq_zero {S T : Set (Subgroup G)} (hST : Disjoint S T) {v w : V}
    (hv : v ∈ kernelSum ρ S) (hw : w ∈ kernelSum ρ T) : ⟪v, w⟫_ℝ = 0 := by
  have h1 (j : J) : ‖e (v + w) j‖ ^ 2 = ‖e v j‖ ^ 2 + ‖e w j‖ ^ 2 := by
    rw [map_add, PiLp.add_apply]
    by_cases hj : (χ j).ker ∈ S
    · rw [C.mem_kernelSum_iff.1 hw j (Set.disjoint_left.1 hST hj), add_zero, norm_zero]
      simp
    · rw [C.mem_kernelSum_iff.1 hv j hj, zero_add, norm_zero]
      simp
  have h2 : ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [← e.norm_map, ← e.norm_map v, ← e.norm_map w, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ h1 j
  rw [norm_add_sq_real] at h2
  linarith

end IsCoordinates

/-! ### Orthogonal sums and joins -/

section Commutative

variable {G : Type*} [CommGroup G] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {σ : G →* (W ≃ₗᵢ[ℝ] W)}

variable (ρ) in
theorem exists_isCoordinates : ∃ (J : Type) (_ : Fintype J) (χ : J → G →* Circle)
    (e : V →ₗᵢ[ℝ] EuclideanSpace ℂ J), IsCoordinates ρ χ e :=
  let ⟨J, i, χ, e, h1, h2⟩ := exists_coordinates ρ
  ⟨J, i, χ, e, h1, h2⟩

variable (ρ) in
/-- For disjoint `S` and `T` the space `V(S ∪ T)` is the orthogonal sum of `V(S)` and `V(T)`. -/
theorem exists_sum_isometry {S T : Set (Subgroup G)} (hST : Disjoint S T) :
    ∃ a : WithLp 2 (kernelSum ρ S × kernelSum ρ T) ≃ₗᵢ[ℝ] kernelSum ρ (S ∪ T),
      ∀ p, (a p : V) = p.fst + p.snd := by
  obtain ⟨J, _, χ, e, C⟩ := exists_isCoordinates ρ
  have hS : kernelSum ρ S ≤ kernelSum ρ (S ∪ T) := sSup_le_sSup fun _ h ↦ ⟨h.1, .inl h.2⟩
  have hT : kernelSum ρ T ≤ kernelSum ρ (S ∪ T) := sSup_le_sSup fun _ h ↦ ⟨h.1, .inr h.2⟩
  let f : WithLp 2 (kernelSum ρ S × kernelSum ρ T) →ₗᵢ[ℝ] kernelSum ρ (S ∪ T) :=
    { toFun := fun p ↦ ⟨p.fst + p.snd, Submodule.add_mem _ (hS p.fst.2) (hT p.snd.2)⟩
      map_add' := fun p q ↦ Subtype.ext (add_add_add_comm (p.fst : V) q.fst p.snd q.snd)
      map_smul' := fun c p ↦ Subtype.ext (smul_add c (p.fst : V) p.snd).symm
      norm_map' := fun p ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        refine (norm_add_sq_real (p.fst : V) p.snd).trans ?_
        rw [C.inner_eq_zero hST p.fst.2 p.snd.2, mul_zero, add_zero]
        rfl }
  refine ⟨LinearIsometryEquiv.ofSurjective f fun v ↦ ?_, fun _ ↦ rfl⟩
  obtain ⟨w, hw, hw'⟩ := C.exists_truncation (fun j ↦ (χ j).ker ∈ S) v
  refine ⟨WithLp.toLp 2 (⟨w, C.mem_kernelSum_iff.2 hw'⟩, ⟨v - w, C.mem_kernelSum_iff.2
    fun j hj ↦ ?_⟩), Subtype.ext (add_sub_cancel w (v : V))⟩
  rw [map_sub, PiLp.sub_apply]
  by_cases h : (χ j).ker ∈ S
  · rw [hw j h, sub_self]
  · rw [hw' j h, sub_zero]
    exact C.mem_kernelSum_iff.1 v.2 j (not_or.2 ⟨h, hj⟩)

variable (ρ) in
/-- **The unit sphere of `V(S ∪ T)`** is the join of the unit spheres of `V(S)` and `V(T)`, for
disjoint `S` and `T`. -/
theorem gHomotopyEquivalent_join {S T : Set (Subgroup G)} (hST : Disjoint S T) :
    GHomotopyEquivalent G (PairJoin (SumSphere ρ S) (SumSphere ρ T)) (SumSphere ρ (S ∪ T)) := by
  obtain ⟨a, ha⟩ := exists_sum_isometry ρ hST
  refine .trans (.of_homeomorph (RepSphere.joinHomeomorph _ _) (RepSphere.joinHomeomorph_smul _ _))
    (.of_homeomorph (RepSphere.congr _ _ a) (RepSphere.congr_smul _ _ a fun g p ↦ Subtype.ext ?_))
  rw [ha, coe_subRep, ha, map_add]
  rfl

variable (ρ) in
theorem finrank_kernelSum_union {S T : Set (Subgroup G)} (hST : Disjoint S T) :
    finrank ℝ (kernelSum ρ (S ∪ T)) = finrank ℝ (kernelSum ρ S) + finrank ℝ (kernelSum ρ T) := by
  obtain ⟨a, -⟩ := exists_sum_isometry ρ hST
  rw [← a.toLinearEquiv.finrank_eq, (WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod]

omit [FiniteDimensional ℝ V] in
variable (ρ) in
theorem kernelSum_empty : kernelSum ρ ∅ = ⊥ := by
  rw [kernelSum, sSup_eq_bot]
  exact fun _ h ↦ h.2.elim

omit [FiniteDimensional ℝ V] in
variable (ρ) in
theorem isEmpty_sumSphere_empty : IsEmpty (SumSphere ρ ∅) := by
  refine ⟨fun x ↦ ?_⟩
  have h1 : (x.1 : V) = 0 := (Submodule.mem_bot ℝ).1 ((kernelSum_empty ρ).le x.1.2)
  have h2 := mem_sphere_zero_iff_norm.1 x.2
  rw [show x.1 = 0 from Subtype.ext h1, norm_zero] at h2
  exact zero_ne_one h2

/-- If the unit spheres of `V(H)` and `W(H)` are `G`-homotopy equivalent for all `H` in a finite set
`S`, then the unit spheres of `V(S)` and `W(S)` are `G`-homotopy equivalent. -/
theorem gHomotopyEquivalent_kernelSum (S : Finset (Subgroup G))
    (h : ∀ H ∈ S, GHomotopyEquivalent G (PartSphere ρ H) (PartSphere σ H)) :
    GHomotopyEquivalent G (SumSphere ρ (S : Set (Subgroup G)))
      (SumSphere σ (S : Set (Subgroup G))) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty]
    have := isEmpty_sumSphere_empty ρ
    have := isEmpty_sumSphere_empty σ
    exact .of_homeomorph .empty fun _ x ↦ isEmptyElim x
  | insert H S hH ih =>
    have hd : Disjoint {H} (S : Set (Subgroup G)) := Set.disjoint_singleton_left.2 hH
    rw [Finset.coe_insert, Set.insert_eq]
    exact ((gHomotopyEquivalent_join ρ hd).symm.trans (PairJoin.gHomotopyEquivalent
      (h H (Finset.mem_insert_self _ _)) (ih fun L hL ↦ h L (Finset.mem_insert_of_mem hL)))).trans
        (gHomotopyEquivalent_join σ hd)

theorem finrank_kernelSum_eq (S : Finset (Subgroup G))
    (h : ∀ H ∈ S, finrank ℝ (kernelPart ρ H) = finrank ℝ (kernelPart σ H)) :
    finrank ℝ (kernelSum ρ (S : Set (Subgroup G))) =
      finrank ℝ (kernelSum σ (S : Set (Subgroup G))) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.coe_empty, kernelSum_empty, kernelSum_empty, finrank_bot, finrank_bot]
  | insert H S hH ih =>
    have hd : Disjoint {H} (S : Set (Subgroup G)) := Set.disjoint_singleton_left.2 hH
    rw [Finset.coe_insert, Set.insert_eq, finrank_kernelSum_union ρ hd,
      finrank_kernelSum_union σ hd, h H (Finset.mem_insert_self _ _),
      ih fun L hL ↦ h L (Finset.mem_insert_of_mem hL)]

variable (ρ) in
theorem gHomotopyEquivalent_univ : GHomotopyEquivalent G (SumSphere ρ Set.univ) (RepSphere ρ) := by
  obtain ⟨J, _, χ, e, C⟩ := exists_isCoordinates ρ
  let a : kernelSum ρ Set.univ ≃ₗᵢ[ℝ] V :=
    LinearIsometryEquiv.ofSurjective (kernelSum ρ Set.univ).subtypeₗᵢ
      fun v ↦ ⟨⟨v, C.kernelSum_univ ▸ Submodule.mem_top⟩, rfl⟩
  exact .of_homeomorph (RepSphere.congr _ _ a) (RepSphere.congr_smul _ _ a fun _ _ ↦ rfl)

variable [Finite G]

/-- **Joins of the summands** (T. tom Dieck, *Transformation Groups*, II(5.19), Exercise 1, the "if"
part). If `S(V(H))` and `S(W(H))` are `G`-homotopy equivalent for all subgroups `H` of the finite
commutative group `G`, then `S(V)` and `S(W)` are `G`-homotopy equivalent. -/
theorem gHomotopyEquivalent_of_kernelPart
    (h : ∀ H, GHomotopyEquivalent G (PartSphere ρ H) (PartSphere σ H)) :
    GHomotopyEquivalent G (RepSphere ρ) (RepSphere σ) := by
  let _ : Fintype (Subgroup G) := .ofFinite _
  have h1 := gHomotopyEquivalent_kernelSum (ρ := ρ) (σ := σ) Finset.univ fun H _ ↦ h H
  rw [Finset.coe_univ] at h1
  exact ((gHomotopyEquivalent_univ ρ).symm.trans h1).trans (gHomotopyEquivalent_univ σ)

/-! ### Dimensions -/

omit [Finite G] in
variable (ρ) in
/-- The fixed set of `H` in `S(V)` is the unit sphere of `V^H = V({L | H ⊆ L})`. -/
theorem nonempty_fixedPoints_homeomorph (H : Subgroup G) :
    Nonempty (fixedPoints H (RepSphere ρ) ≃ₜ sphere (0 : kernelSum ρ (Set.Ici H)) 1) := by
  obtain ⟨J, _, χ, e, C⟩ := exists_isCoordinates ρ
  have h1 : Continuous fun x : fixedPoints H (RepSphere ρ) ↦ (x.1.1 : V) :=
    (continuous_subtype_val (p := fun v : V ↦ v ∈ sphere (0 : V) 1)).comp
      (continuous_subtype_val (p := fun x : RepSphere ρ ↦ x ∈ fixedPoints H (RepSphere ρ)))
  have h2 : Continuous fun y : sphere (0 : kernelSum ρ (Set.Ici H)) 1 ↦ (y.1.1 : V) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ⟨{
    toFun := fun x ↦ ⟨⟨x.1.1, C.mem_kernelSum_Ici_iff.2 fun g hg ↦
      congrArg Subtype.val (x.2 ⟨g, hg⟩)⟩, x.1.2⟩
    invFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, fun g ↦
      Subtype.ext (C.mem_kernelSum_Ici_iff.1 y.1.2 g g.2)⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := (h1.subtype_mk _).subtype_mk _
    continuous_invFun :=
      (h2.subtype_mk (p := fun v : V ↦ v ∈ sphere (0 : V) 1) _).subtype_mk _ }⟩

/-- **The dimensions of the summands.** If `S(V)` and `S(W)` are `G`-homotopy equivalent, then
`V(H)` and `W(H)` have the same dimension for every subgroup `H`. -/
theorem finrank_kernelPart_eq (h : GHomotopyEquivalent G (RepSphere ρ) (RepSphere σ))
    (H : Subgroup G) : finrank ℝ (kernelPart ρ H) = finrank ℝ (kernelPart σ H) := by
  classical
  let _ : Fintype (Subgroup G) := .ofFinite _
  induction H using WellFoundedGT.induction with
  | ind H ih =>
    have h1 : finrank ℝ (kernelSum ρ (Set.Ici H)) = finrank ℝ (kernelSum σ (Set.Ici H)) := by
      obtain ⟨e⟩ := h.fixed H
      obtain ⟨a⟩ := nonempty_fixedPoints_homeomorph ρ H
      obtain ⟨b⟩ := nonempty_fixedPoints_homeomorph σ H
      exact (RadialMap.hasIndex_sphere rfl).congr (RadialMap.hasIndex_sphere rfl)
        ((a.symm.toHomotopyEquiv.trans e).trans b.toHomotopyEquiv)
    have hd : Disjoint {H} (Set.Ioi H) := Set.disjoint_singleton_left.2 (lt_irrefl H)
    have h2 := finrank_kernelSum_eq (ρ := ρ) (σ := σ) (Finset.univ.filter (H < ·)) fun L hL ↦
      ih L (Finset.mem_filter.1 hL).2
    rw [Finset.coe_filter_univ] at h2
    rw [← Set.insert_Ioi, Set.insert_eq, finrank_kernelSum_union ρ hd,
      finrank_kernelSum_union σ hd] at h1
    exact Nat.add_right_cancel (h1.trans (congrArg _ h2.symm))

end Commutative

end TopComb.RealRep
