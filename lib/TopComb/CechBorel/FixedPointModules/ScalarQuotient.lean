module

public import TopComb.ClassifyingSpaces.FiniteSkeleta.CyclicPairLocalization

/-!
# Extension of scalars along a linear functional, by generators and relations

Let `K` be a commutative ring, let a family of endomorphisms `ρ b`, `b ∈ β`, act on a `K`-module
`M`, and let `η : β → K` be a function. For a module `M` over a `K`-algebra `R` and a homomorphism
of algebras `η : R → K`, the tensor product `M ⊗_R K_η` is the quotient of `M` by the span of the
elements `ρ(b) x - η(b) x`. This file contains the properties of this quotient that are used for
T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.15) and III.(4.34).

* `TopComb.FixedPointModules.scalarRelations`, `TopComb.FixedPointModules.ScalarQuotient`: the span
  of the relations and the quotient;
* `TopComb.FixedPointModules.ScalarQuotient.map`: functoriality;
* `TopComb.FixedPointModules.ScalarQuotient.bijective_map`: a linear map that is an isomorphism
  after inverting an element `b₀` with `η(b₀) = 1` induces an isomorphism of the quotients;
* `TopComb.FixedPointModules.residueProjection`: the projection of a graded module onto the degrees
  in a residue class; `TopComb.FixedPointModules.isInternal_residuePart`: the grading of the
  quotient by residue classes.
-/

@[expose] public section

noncomputable section

open scoped DirectSum

namespace TopComb.FixedPointModules

section Quotient

variable {K : Type*} [CommRing K] {β : Type*} {M N P : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
  (ρ : β → Module.End K M) (ρ' : β → Module.End K N) (ρ'' : β → Module.End K P) (η : β → K)

/-- The span of the elements `ρ(b) x - η(b) x`. -/
def scalarRelations : Submodule K M :=
  Submodule.span K {z | ∃ (b : β) (x : M), z = ρ b x - η b • x}

/-- The elements `ρ(b) x - η(b) x` are relations. -/
theorem sub_mem_scalarRelations (b : β) (x : M) : ρ b x - η b • x ∈ scalarRelations ρ η :=
  Submodule.subset_span ⟨b, x, rfl⟩

/-- The quotient `M ⊗_R K_η` of `M` by the relations `ρ(b) x = η(b) x`. -/
abbrev ScalarQuotient : Type _ := M ⧸ scalarRelations ρ η

variable {ρ ρ' ρ'' η}

/-- A linear map with `f (ρ(b) x) = η(b) f(x)` vanishes on the relations. -/
theorem scalarRelations_le_ker {f : M →ₗ[K] P} (hf : ∀ b x, f (ρ b x) = η b • f x) :
    scalarRelations ρ η ≤ LinearMap.ker f := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨b, x, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hf, sub_self]

/-- A linear map that commutes with the operations carries relations to relations. -/
theorem map_mem_scalarRelations {f : M →ₗ[K] N} (hf : ∀ b x, f (ρ b x) = ρ' b (f x)) {x : M}
    (hx : x ∈ scalarRelations ρ η) : f x ∈ scalarRelations ρ' η := by
  suffices h : scalarRelations ρ η ≤ (scalarRelations ρ' η).comap f from h hx
  refine Submodule.span_le.2 ?_
  rintro _ ⟨b, x, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, map_smul, hf]
  exact sub_mem_scalarRelations ρ' η b (f x)

namespace ScalarQuotient

/-- The map of the quotients induced by a linear map that commutes with the operations. -/
def map (f : M →ₗ[K] N) (hf : ∀ b x, f (ρ b x) = ρ' b (f x)) :
    ScalarQuotient ρ η →ₗ[K] ScalarQuotient ρ' η :=
  Submodule.mapQ _ _ f fun _ hx ↦ map_mem_scalarRelations hf hx

/-- The induced map on the class of `x`. -/
@[simp] theorem map_mk (f : M →ₗ[K] N) (hf : ∀ b x, f (ρ b x) = ρ' b (f x)) (x : M) :
    map (η := η) f hf (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := rfl

/-- The linear map on the quotient induced by a map with `f (ρ(b) x) = η(b) f(x)`. -/
def lift (f : M →ₗ[K] P) (hf : ∀ b x, f (ρ b x) = η b • f x) : ScalarQuotient ρ η →ₗ[K] P :=
  (scalarRelations ρ η).liftQ f (scalarRelations_le_ker hf)

/-- The induced map on the class of `x`. -/
@[simp] theorem lift_mk (f : M →ₗ[K] P) (hf : ∀ b x, f (ρ b x) = η b • f x) (x : M) :
    lift f hf (Submodule.Quotient.mk x) = f x := rfl

/-- In the quotient `ρ(b) x` and `η(b) x` agree. -/
theorem mk_apply (b : β) (x : M) : (Submodule.Quotient.mk (ρ b x) : ScalarQuotient ρ η) =
    η b • Submodule.Quotient.mk x := by
  rw [← Submodule.Quotient.mk_smul]
  exact (Submodule.Quotient.eq _).2 (sub_mem_scalarRelations ρ η b x)

/-- An operation with `η(b) = 1` and its powers become the identity in the quotient. -/
theorem mk_pow {b : β} (hb : η b = 1) (r : ℕ) (x : M) :
    (Submodule.Quotient.mk ((ρ b ^ r) x) : ScalarQuotient ρ η) = Submodule.Quotient.mk x := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ', mul_apply_eq_comp, mk_apply, hb, one_smul, ih]

/-- **Localization and extension of scalars**: let `b₀` be an element with `η(b₀) = 1` whose
operations on `N` commute with all operations. A map that is an isomorphism after inverting `b₀`
induces an isomorphism of the quotients by the relations `ρ(b) x = η(b) x`. -/
theorem bijective_map {b₀ : β} (hb₀ : η b₀ = 1) (hc : ∀ b, Commute (ρ' b₀) (ρ' b))
    (f : M →ₗ[K] N) (hf : ∀ b x, f (ρ b x) = ρ' b (f x))
    (hloc : EndLocalIso (ρ b₀) (ρ' b₀) f) : Function.Bijective (map (η := η) f hf) := by
  have hstab : ∀ z ∈ (scalarRelations ρ η).map f, ρ' b₀ z ∈ (scalarRelations ρ η).map f := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨ρ b₀ x, ?_, hf b₀ x⟩
    rw [SetLike.mem_coe, ← Submodule.Quotient.mk_eq_zero, mk_apply, hb₀, one_smul]
    exact (Submodule.Quotient.mk_eq_zero _).2 hx
  have hlift : scalarRelations ρ' η ≤ powerPreimage (ρ' b₀) ((scalarRelations ρ η).map f)
      hstab := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, y, rfl⟩
    obtain ⟨r, x, hx⟩ := hloc.2 y
    refine ⟨r, _, sub_mem_scalarRelations ρ η b x, ?_⟩
    rw [map_sub, map_smul, map_sub, map_smul, hf, hx, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ((hc b).pow_left r).eq]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun q hq ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [map_mk, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨r, x', hx', h₁⟩ := hlift hq
    obtain ⟨s, h₂⟩ := hloc.1 ((ρ b₀ ^ r) x - x') (by
      rw [map_sub, h₁, map_end_pow (hf b₀), sub_self])
    have h₃ := mk_pow (ρ := ρ) (η := η) hb₀ s ((ρ b₀ ^ r) x - x')
    rw [h₂, Submodule.Quotient.mk_zero, Submodule.Quotient.mk_sub, mk_pow hb₀,
      (Submodule.Quotient.mk_eq_zero _).2 hx', sub_zero] at h₃
    exact h₃.symm
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨r, x, hx⟩ := hloc.2 y
    exact ⟨Submodule.Quotient.mk x, by rw [map_mk, hx, mk_pow hb₀]⟩

end ScalarQuotient

end Quotient

/-! ### Gradings by residue classes -/

section Residue

variable {K : Type*} [CommRing K] (m : ℕ) (V : ℕ → Type*) [∀ n, AddCommGroup (V n)]
  [∀ n, Module K (V n)]

/-- The projection of a graded module onto the sum of the degrees in the residue class `d`
modulo `m`. -/
def residueProjection (d : ZMod m) : (⨁ n, V n) →ₗ[K] ⨁ n, V n :=
  DirectSum.toModule K ℕ _ fun n ↦ if (n : ZMod m) = d then DirectSum.lof K ℕ V n else 0

variable {m V}

/-- The projection on a homogeneous element of a degree in the residue class. -/
theorem residueProjection_lof_self (n : ℕ) (x : V n) :
    residueProjection (K := K) m V n (DirectSum.lof K ℕ V n x) = DirectSum.lof K ℕ V n x := by
  rw [residueProjection, DirectSum.toModule_lof, ite_eq_left rfl]

/-- The projection on a homogeneous element of another degree. -/
theorem residueProjection_lof_of_ne {d : ZMod m} {n : ℕ} (h : (n : ZMod m) ≠ d) (x : V n) :
    residueProjection (K := K) m V d (DirectSum.lof K ℕ V n x) = 0 := by
  rw [residueProjection, DirectSum.toModule_lof, ite_eq_right h, LinearMap.zero_apply]

/-- The components of the projection. -/
theorem residueProjection_apply (d : ZMod m) (x : ⨁ n, V n) (n : ℕ) :
    residueProjection (K := K) m V d x n = if (n : ZMod m) = d then x n else 0 := by
  classical
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, ite_self]
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply]
    split_ifs
    · rfl
    · exact add_zero 0
  | of k x =>
    by_cases hk : (k : ZMod m) = d
    · subst hk
      refine (congrArg (fun y : ⨁ n, V n ↦ y n) (residueProjection_lof_self (K := K) k x)).trans ?_
      by_cases hn : n = k
      · subst hn
        rw [ite_eq_left rfl]
        rfl
      · have h₀ : (DirectSum.lof K ℕ V k x) n = 0 := DirectSum.of_eq_of_ne _ _ _ hn
        rw [h₀]
        split_ifs
        · exact h₀.symm
        · rfl
    · refine (congrArg (fun y : ⨁ n, V n ↦ y n)
        (residueProjection_lof_of_ne (K := K) hk x)).trans ?_
      rw [DirectSum.zero_apply]
      split_ifs with h
      · refine (DirectSum.of_eq_of_ne _ _ _ ?_).symm
        rintro rfl
        exact hk h
      · rfl

/-- The projection is idempotent. -/
theorem residueProjection_idem (d : ZMod m) (x : ⨁ n, V n) :
    residueProjection (K := K) m V d (residueProjection (K := K) m V d x) =
      residueProjection (K := K) m V d x := by
  refine DFinsupp.ext fun n ↦ ?_
  change residueProjection (K := K) m V d _ n = residueProjection (K := K) m V d x n
  rw [residueProjection_apply, residueProjection_apply]
  split_ifs <;> rfl

/-- The projections onto different residue classes are orthogonal. -/
theorem residueProjection_of_ne {d d' : ZMod m} (h : d ≠ d') (x : ⨁ n, V n) :
    residueProjection (K := K) m V d (residueProjection (K := K) m V d' x) = 0 := by
  refine DFinsupp.ext fun n ↦ ?_
  change residueProjection (K := K) m V d _ n = 0
  rw [residueProjection_apply, residueProjection_apply]
  split_ifs with h₁ h₂
  · exact absurd (h₁.symm.trans h₂) h
  · rfl
  · rfl

/-- The projections onto the residue classes add up to the identity. -/
theorem sum_residueProjection [NeZero m] (x : ⨁ n, V n) :
    ∑ d, residueProjection (K := K) m V d x = x := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, Finset.sum_const_zero]
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
  | of n x =>
    refine (Finset.sum_eq_single (n : ZMod m) (fun d _ hd ↦
      residueProjection_lof_of_ne (K := K) (Ne.symm hd) x)
      fun h ↦ absurd (Finset.mem_univ _) h).trans ?_
    exact residueProjection_lof_self (K := K) n x

/-- A graded linear map commutes with the projections. -/
theorem residueProjection_comm {V' : ℕ → Type*} [∀ n, AddCommGroup (V' n)] [∀ n, Module K (V' n)]
    (f : (⨁ n, V n) →ₗ[K] ⨁ n, V' n)
    (hf : ∀ (n i : ℕ) (x : V n), (i : ZMod m) ≠ n → f (DirectSum.lof K ℕ V n x) i = 0)
    (d : ZMod m) (x : ⨁ n, V n) :
    f (residueProjection (K := K) m V d x) = residueProjection (K := K) m V' d (f x) := by
  refine LinearMap.congr_fun (f := f ∘ₗ residueProjection (K := K) m V d)
    (g := residueProjection (K := K) m V' d ∘ₗ f)
    (DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun z ↦ ?_) x
  change f (residueProjection (K := K) m V d (DirectSum.lof K ℕ V n z)) =
    residueProjection (K := K) m V' d (f (DirectSum.lof K ℕ V n z))
  refine DFinsupp.ext fun i ↦ ?_
  change f _ i = residueProjection (K := K) m V' d _ i
  rw [residueProjection_apply]
  by_cases hn : (n : ZMod m) = d
  · subst hn
    rw [residueProjection_lof_self]
    split_ifs with hi
    · rfl
    · exact hf n i z hi
  · rw [residueProjection_lof_of_ne hn, map_zero]
    split_ifs with hi
    · exact (hf n i z fun h ↦ hn (h.symm.trans hi)).symm
    · rfl

variable {β : Type*} (ρ : β → Module.End K (⨁ n, V n)) (η : β → K)

/-- The part of the quotient in the residue class `d`: the classes of the elements whose degrees
lie in `d`. -/
def residuePart (d : ZMod m) : Submodule K (ScalarQuotient ρ η) :=
  (LinearMap.range (residueProjection (K := K) m V d)).map (scalarRelations ρ η).mkQ

variable {ρ η}

/-- The class of a homogeneous element lies in the part of its degree. -/
theorem mk_mem_residuePart (n : ℕ) (x : V n) :
    (Submodule.Quotient.mk (DirectSum.lof K ℕ V n x) : ScalarQuotient ρ η) ∈
      residuePart (m := m) ρ η n :=
  ⟨_, ⟨_, residueProjection_lof_self (K := K) n x⟩, rfl⟩

/-- **The grading of the quotient**: if the projections onto the residue classes map relations to
relations, the quotient is the direct sum of its parts. -/
theorem isInternal_residuePart [NeZero m]
    (h : ∀ (d : ZMod m), ∀ x ∈ scalarRelations ρ η,
      residueProjection (K := K) m V d x ∈ scalarRelations ρ η) :
    DirectSum.IsInternal (residuePart (m := m) ρ η) := by
  classical
  let π (d : ZMod m) : ScalarQuotient ρ η →ₗ[K] ScalarQuotient ρ η :=
    Submodule.mapQ _ _ (residueProjection (K := K) m V d) (h d)
  have h₁ (d : ZMod m) {y} (hy : y ∈ residuePart (m := m) ρ η d) : π d y = y := by
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hy
    exact congrArg (Submodule.Quotient.mk) (residueProjection_idem d x)
  have h₂ {d d' : ZMod m} (hd : d ≠ d') {y} (hy : y ∈ residuePart (m := m) ρ η d') :
      π d y = 0 := by
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hy
    exact (congrArg (Submodule.Quotient.mk) (residueProjection_of_ne hd x)).trans
      (Submodule.Quotient.mk_zero _)
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro d
    rw [Submodule.disjoint_def]
    intro y hy hy'
    rw [← h₁ d hy]
    have : (⨆ (j : ZMod m) (_ : j ≠ d), residuePart (m := m) ρ η j) ≤ LinearMap.ker (π d) :=
      iSup₂_le fun j hj z hz ↦ h₂ (Ne.symm hj) hz
    exact this hy'
  · refine eq_top_iff.2 fun y _ ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hx : (Submodule.Quotient.mk x : ScalarQuotient ρ η) =
        ∑ d, Submodule.Quotient.mk (residueProjection (K := K) m V d x) := by
      rw [← Submodule.mkQ_apply]
      conv_lhs => rw [← sum_residueProjection (K := K) (m := m) x, map_sum]
      rfl
    rw [hx]
    exact Submodule.sum_mem _ fun d _ ↦ Submodule.mem_iSup_of_mem d ⟨_, ⟨x, rfl⟩, rfl⟩

end Residue

end TopComb.FixedPointModules
