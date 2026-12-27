module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TopComb.InjectiveWords.Coefficients
public import TopComb.Nerve.ContractibleUnions
public import TopComb.Nerve.Wedge
public import TopComb.SimplicialTopology.ReducedHomology

/-!
# Reduced homology of simplicial complexes with coefficients in a module

Let `K` be a simplicial complex and `R` a commutative ring.

* `TopComb.augmentedChains R K`: the augmented chain complex of `K` over `R`, graded by the number
  of vertices of the faces.
* `TopComb.reducedCoeffHomology K M r`: the reduced homology `H̃_r(K; M)` with coefficients in an
  `R`-module `M`, for all integers `r`. It is `M` for the complex without faces and `r = -1`.
* `TopComb.nonempty_homology_augmentedChains_points_join_equiv`: the homology of the join of
  `D + 1` points with a complex.
* `TopComb.nonempty_homology_augmentedChains_iterSuspension_equiv`: the homology of the iterated
  suspensions of a complex, which may have no faces.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Section 3.6.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex CategoryTheory
open TopComb.Nerve TopComb.SetChain TopComb.PosetProducts TopComb.SimplicialTopology
open scoped TensorProduct DirectSum ContinuousMap

namespace TopComb

section Definition

variable {α : Type}

/-- **The augmented chain complex** of a simplicial complex `K` over `R`. The chains in degree `j`
are the linear combinations of the faces with `j` vertices, the empty face included. The signs of
the boundary map are given by a chosen linear order of the vertices. -/
def augmentedChains (R : Type) [CommRing R] (K : PreAbstractSimplicialComplex α) :
    ChainComplex (ModuleCat.{0} R) ℕ :=
  @faceComplex α (Classical.choice (exists_linearOrder α)) R _ (augFaces K) augFaces_down

instance (R : Type) [CommRing R] (K : PreAbstractSimplicialComplex α) (q : ℕ) :
    Module.Free R ((augmentedChains R K).X q) :=
  let := Classical.choice (exists_linearOrder α)
  inferInstanceAs (Module.Free R ((faceComplex R (S := augFaces K) augFaces_down).X q))

/-- The family of modules `H 0, H 1, …`, extended by zero to all integers. -/
def extendByZero {R : Type} [CommRing R] (H : ℕ → ModuleCat.{0} R) : ℤ → ModuleCat.{0} R
  | .ofNat j => H j
  | .negSucc _ => ModuleCat.of R PUnit

/-- **Reduced homology with coefficients**: the reduced homology `H̃_r(K; M)` of a simplicial
complex `K` with coefficients in an `R`-module `M`, for `r ∈ ℤ`. It is the homology of the
augmented chain complex of `K`, tensored with `M`. An abelian group is regarded as a module over
the integers. -/
def reducedCoeffHomology {R : Type} [CommRing R] (K : PreAbstractSimplicialComplex α)
    (M : ModuleCat.{0} R) (r : ℤ) : ModuleCat.{0} R :=
  extendByZero (coeffHomology M (augmentedChains R K)) (r + 1)

theorem nonempty_extendByZero_equiv {R : Type} [CommRing R] (H : ℕ → ModuleCat.{0} R) (n : ℕ) :
    ∀ j : ℕ, Nonempty (iterDegreeShift H n j ≃ₗ[R] extendByZero H ((j : ℤ) - n)) := by
  induction n with
  | zero =>
    intro j
    rw [Nat.cast_zero, sub_zero]
    exact ⟨LinearEquiv.refl _ _⟩
  | succ n ih =>
    rintro (- | j)
    · rw [show ((0 : ℕ) : ℤ) - (n + 1 : ℕ) = Int.negSucc n by rw [Int.negSucc_eq]; push_cast; ring]
      exact ⟨LinearEquiv.refl _ _⟩
    · rw [show ((j + 1 : ℕ) : ℤ) - (n + 1 : ℕ) = j - n by push_cast; ring]
      exact ih j

end Definition

/-! ### Invariance -/

section Invariance

variable {α β R : Type} [CommRing R]

/-- The homology of the augmented chain complex, for a given order of the vertices. -/
theorem nonempty_homology_augmentedChains_equiv [o : LinearOrder α]
    (K : PreAbstractSimplicialComplex α) (j : ℕ) :
    Nonempty ((augmentedChains R K).homology j ≃ₗ[R] ReducedHomology R K j) := by
  have h := @nonempty_reducedHomology_map_equiv α α (Classical.choice (exists_linearOrder α)) o R _
    id Function.injective_id K j
  rwa [PreAbstractSimplicialComplex.map_id] at h

theorem nonempty_homology_augmentedChains_map_equiv [i : DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (K : PreAbstractSimplicialComplex α) (j : ℕ) :
    Nonempty ((augmentedChains R K).homology j ≃ₗ[R] (augmentedChains R (K.map f)).homology j) := by
  let oα := Classical.choice (exists_linearOrder α)
  let oβ := Classical.choice (exists_linearOrder β)
  obtain rfl : i = oβ.toDecidableEq := Subsingleton.elim _ _
  exact nonempty_reducedHomology_map_equiv (R := R) hf K j

theorem subsingleton_homology_augmentedChains_zero {K : PreAbstractSimplicialComplex α}
    (hK : K ≠ ⊥) : Subsingleton ((augmentedChains R K).homology 0) := by
  let := Classical.choice (exists_linearOrder α)
  obtain ⟨s, hs⟩ := exists_mem_of_ne_bot hK
  exact subsingleton_reducedHomology_zero (R := R) hs

theorem nonempty_homology_augmentedChains_bot_equiv :
    Nonempty ((augmentedChains R (⊥ : PreAbstractSimplicialComplex α)).homology 0 ≃ₗ[R] R) := by
  let := Classical.choice (exists_linearOrder α)
  exact nonempty_reducedHomology_bot_zero (α := α) (R := R)

/-- The homology in degree zero depends only on whether the complex has faces. -/
theorem nonempty_homology_augmentedChains_zero_equiv {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (h : K = ⊥ ↔ L = ⊥) :
    Nonempty ((augmentedChains R K).homology 0 ≃ₗ[R] (augmentedChains R L).homology 0) := by
  by_cases hK : K = ⊥
  · obtain rfl := h.1 hK
    subst hK
    obtain ⟨e₁⟩ := nonempty_homology_augmentedChains_bot_equiv (α := α) (R := R)
    obtain ⟨e₂⟩ := nonempty_homology_augmentedChains_bot_equiv (α := β) (R := R)
    exact ⟨e₁.trans e₂.symm⟩
  · have h₁ := subsingleton_homology_augmentedChains_zero (R := R) hK
    have h₂ := subsingleton_homology_augmentedChains_zero (R := R) (mt h.2 hK)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- In positive degrees the homology of the augmented chain complex is `simplicialRedHom`. -/
def simplicialRedHomEquiv (K : PreAbstractSimplicialComplex α) (d : ℕ) :
    simplicialRedHom R K d ≃ₗ[R] (augmentedChains R K).homology (d + 1) :=
  let := Classical.choice (exists_linearOrder α)
  reducedHomologyEquiv R K d

/-- **Homotopy invariance** of the homology of the augmented chain complex. -/
theorem nonempty_homology_augmentedChains_equiv_of_homotopyEquiv
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (e : Poly K ≃ₕ Poly L) (j : ℕ) :
    Nonempty ((augmentedChains R K).homology j ≃ₗ[R] (augmentedChains R L).homology j) := by
  classical
  let := Classical.choice (exists_linearOrder {a : α // ({a} : Finset α) ∈ K})
  let := Classical.choice (exists_linearOrder {b : β // ({b} : Finset β) ∈ L})
  have h₁ := nonempty_homology_augmentedChains_map_equiv (R := R)
    (Function.Embedding.subtype fun a : α => ({a} : Finset α) ∈ K).injective
      (PreCx.toCx K).toPreAbstractSimplicialComplex j
  have h₂ := nonempty_homology_augmentedChains_map_equiv (R := R)
    (Function.Embedding.subtype fun b : β => ({b} : Finset β) ∈ L).injective
      (PreCx.toCx L).toPreAbstractSimplicialComplex j
  rw [PreCx.toCx_map] at h₁ h₂
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  obtain ⟨a₁⟩ := nonempty_homology_augmentedChains_equiv (R := R)
    (PreCx.toCx K).toPreAbstractSimplicialComplex j
  obtain ⟨a₂⟩ := nonempty_homology_augmentedChains_equiv (R := R)
    (PreCx.toCx L).toPreAbstractSimplicialComplex j
  obtain ⟨b⟩ := nonempty_reducedHomology_equiv_of_homotopyEquiv (R := R)
    (((PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top K)).toHomotopyEquiv.trans
      e).trans (PreCx.polyHomeomorph ⊤
        (PreAbstractSimplicialComplex.le_top L)).symm.toHomotopyEquiv) j
  exact ⟨((e₁.symm.trans a₁).trans b).trans (a₂.symm.trans e₂)⟩

/-- In degree `-1` the reduced homology is `M ⊗ H̃_{-1}(K; R)`. -/
theorem nonempty_reducedCoeffHomology_neg_one_equiv [IsDomain R] [IsPrincipalIdealRing R]
    (K : PreAbstractSimplicialComplex α) (M : ModuleCat.{0} R) :
    Nonempty (reducedCoeffHomology K M (-1) ≃ₗ[R] M ⊗[R] (augmentedChains R K).homology 0) := by
  obtain ⟨e⟩ := nonempty_coeffHomology_equiv M (augmentedChains R K) 0
  let : Unique (degreeShift (fun i => torOne M ((augmentedChains R K).homology i)) 0) :=
    inferInstanceAs (Unique PUnit)
  exact ⟨e.trans LinearEquiv.prodUnique⟩

/-- For the complex without faces `H̃_{-1} = M`. -/
theorem nonempty_reducedCoeffHomology_bot_equiv [IsDomain R] [IsPrincipalIdealRing R]
    (M : ModuleCat.{0} R) :
    Nonempty (reducedCoeffHomology (⊥ : PreAbstractSimplicialComplex α) M (-1) ≃ₗ[R] M) := by
  obtain ⟨e₁⟩ := nonempty_reducedCoeffHomology_neg_one_equiv (⊥ : PreAbstractSimplicialComplex α) M
  obtain ⟨e₂⟩ := nonempty_homology_augmentedChains_bot_equiv (α := α) (R := R)
  exact ⟨(e₁.trans (TensorProduct.congr (LinearEquiv.refl R M) e₂)).trans (TensorProduct.rid R M)⟩

/-- For a complex with faces `H̃_{-1} = 0`. -/
theorem subsingleton_reducedCoeffHomology_neg_one [IsDomain R] [IsPrincipalIdealRing R]
    {K : PreAbstractSimplicialComplex α} (hK : K ≠ ⊥) (M : ModuleCat.{0} R) :
    Subsingleton (reducedCoeffHomology K M (-1)) := by
  obtain ⟨e⟩ := nonempty_reducedCoeffHomology_neg_one_equiv K M
  have := subsingleton_homology_augmentedChains_zero (R := R) hK
  exact e.injective.subsingleton

end Invariance

/-! ### Joins with points and suspensions -/

section Points

variable (R : Type) [CommRing R]

theorem card_eq_one_of_mem_points {m : ℕ} {s : Finset (Fin m)} (hs : s ∈ points m) :
    s.card = 1 := by
  obtain ⟨i, rfl⟩ := mem_points.1 hs
  exact Finset.card_singleton i

/-- The cycle `∑ a_j ({j + 1} - {0})`. -/
def pointsCycle (D : ℕ) : (Fin D →₀ R) →ₗ[R] cycles R (augFaces (points (D + 1))) 0 :=
  LinearMap.codRestrict _ (Finsupp.lsum R fun j : Fin D =>
    (Finsupp.lsingle {j.succ} - Finsupp.lsingle {0} : R →ₗ[R] Finset (Fin (D + 1)) →₀ R))
    fun a => by
      refine Submodule.sum_mem _ fun j _ => ⟨?_, ?_⟩
      · exact Submodule.sub_mem _
          (Finsupp.single_mem_supported R _ ⟨.inr (mem_points.2 ⟨_, rfl⟩), rfl⟩)
          (Finsupp.single_mem_supported R _ ⟨.inr (mem_points.2 ⟨_, rfl⟩), rfl⟩)
      · change bd R (Finsupp.single {j.succ} (a j) - Finsupp.single {0} (a j)) = 0
        rw [map_sub, bd_single_vertex, bd_single_vertex, sub_self]

theorem pointsCycle_apply_succ (D : ℕ) (a : Fin D →₀ R) (i : Fin D) :
    (pointsCycle R D a).1 {i.succ} = a i := by
  change (a.sum fun j x => (Finsupp.single {j.succ} x - Finsupp.single {0} x :
    Finset (Fin (D + 1)) →₀ R)) {i.succ} = a i
  rw [Finsupp.sum_apply, Finsupp.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem faces_points_eq_empty (m d : ℕ) : faces (augFaces (points m)) (d + 2) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun s hs => ?_
  rcases hs with ⟨rfl | hs, h⟩
  · simp at h
  · have := card_eq_one_of_mem_points hs
    omega

/-- The reduced homology of `D + 1` points is free of rank `D` in degree zero. -/
theorem nonempty_redHom_points_equiv (D : ℕ) :
    Nonempty ((Fin D → R) ≃ₗ[R] RedHom R (augFaces (points (D + 1))) 0) := by
  refine ⟨(Finsupp.linearEquivFunOnFinite R R (Fin D)).symm.trans
    (LinearEquiv.ofBijective (homClass R _ 0 ∘ₗ pointsCycle R D) ⟨?_, fun b => ?_⟩)⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have h := homClass_eq_zero_iff.1 ha
    rw [boundaries, faces_points_eq_empty, Finsupp.supported_empty, Submodule.map_bot,
      Submodule.mem_bot] at h
    ext i
    rw [← pointsCycle_apply_succ, h]
    rfl
  · obtain ⟨z, rfl⟩ := homClass_surjective _ b
    let a : Fin D →₀ R := Finsupp.equivFunOnFinite.symm fun i => z.1 {i.succ}
    refine ⟨a, congrArg (homClass R _ 0) ?_⟩
    -- the difference is a cycle that is a multiple of the vertex `0`
    set w := pointsCycle R D a - z with hw
    have hwi (i : Fin D) : w.1 {i.succ} = 0 := by
      change (pointsCycle R D a).1 {i.succ} - z.1 {i.succ} = 0
      rw [pointsCycle_apply_succ]
      exact sub_self _
    have hw' : w.1 = Finsupp.single {0} (w.1 {0}) := by
      ext s
      by_cases hs : s = {0}
      · subst hs
        simp
      rw [Finsupp.single_eq_of_ne hs]
      by_contra h
      obtain ⟨rfl | hs', h'⟩ := (supp_iff R).1 w.2.1 s h
      · simp at h'
      · obtain ⟨i, rfl⟩ := mem_points.1 hs'
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 fun h : i = 0 => hs (by rw [h])
        exact h (hwi j)
    have h₀ : w.1 {0} = 0 := by
      have h := w.2.2
      rwa [SetLike.mem_coe, LinearMap.mem_ker, hw', bd_single_vertex,
        Finsupp.single_eq_zero] at h
    have : w = 0 := Subtype.ext (by rw [hw', h₀, Finsupp.single_zero]; rfl)
    exact sub_eq_zero.1 this

variable {R}

/-- A direct sum with one summand that is different from zero. -/
theorem nonempty_directSum_equiv {ι : Type*} [DecidableEq ι] (M : ι → Type*)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (i₀ : ι)
    (h : ∀ i, i ≠ i₀ → Subsingleton (M i)) : Nonempty ((⨁ i, M i) ≃ₗ[R] M i₀) := by
  refine ⟨LinearEquiv.ofBijective (DirectSum.component R ι M i₀) ⟨fun a b hab => ?_, fun x =>
    ⟨DirectSum.lof R ι M i₀ x, DirectSum.component.lof_self R _ _⟩⟩⟩
  refine DFinsupp.ext fun i => ?_
  by_cases hi : i = i₀
  · subst hi
    exact hab
  · exact (h i hi).elim _ _

variable [IsDomain R] [IsPrincipalIdealRing R] {β : Type}

/-- **The homology of the join of `D + 1` points with a complex `L`** is the direct sum of `D`
copies of the homology of `L`, in one degree higher. The complex `L` may have no faces. -/
theorem nonempty_homology_augmentedChains_points_join_equiv (D : ℕ)
    (L : PreAbstractSimplicialComplex β) (j : ℕ) :
    Nonempty ((augmentedChains R ((points (D + 1)).join L)).homology j ≃ₗ[R]
      (Fin D → degreeShift (fun i => (augmentedChains R L).homology i) j)) := by
  classical
  let := Classical.choice (exists_linearOrder β)
  let := Classical.choice (exists_linearOrder (Fin (D + 1) ⊕ β))
  have hpt : ({0} : Finset (Fin (D + 1))) ∈ points (D + 1) := mem_points.2 ⟨0, rfl⟩
  have h₀ : Subsingleton (ReducedHomology R (points (D + 1)) 0) :=
    subsingleton_reducedHomology_zero hpt
  have h₂ (p : ℕ) : Subsingleton (ReducedHomology R (points (D + 1)) (p + 2)) :=
    subsingleton_reducedHomology_of_card_lt (Nat.succ_pos _) fun s hs => by
      rw [card_eq_one_of_mem_points hs]
      omega
  have h₁ : ReducedHomology R (points (D + 1)) 1 ≃ₗ[R] (Fin D → R) :=
    (reducedHomologyEquiv R (points (D + 1)) 0).symm.trans
      (nonempty_redHom_points_equiv R D).some.symm
  have hfree (p : ℕ) : Module.IsTorsionFree R (ReducedHomology R (points (D + 1)) p) := by
    have : Module.Free R (ReducedHomology R (points (D + 1)) p) := by
      rcases p with - | - | p
      · infer_instance
      · exact Module.Free.of_equiv h₁.symm
      · infer_instance
    infer_instance
  obtain ⟨e₁⟩ := nonempty_homology_augmentedChains_equiv (R := R) ((points (D + 1)).join L) j
  obtain ⟨e₂⟩ := nonempty_reducedHomology_join_equiv (R := R) (points (D + 1)) L j
    fun p q _ => Or.inl (hfree p)
  rcases j with - | j
  · have h₃ : Subsingleton (⨁ x : Finset.antidiagonal 0, ReducedHomology R (points (D + 1)) x.1.1
        ⊗[R] ReducedHomology R L x.1.2) := by
      refine ⟨fun a b => DFinsupp.ext fun x => ?_⟩
      obtain ⟨⟨p, q⟩, hx⟩ := x
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by simpa using hx
      exact Subsingleton.elim _ _
    have h₄ : Subsingleton (degreeShift (fun i => (augmentedChains R L).homology i) 0) :=
      inferInstanceAs (Subsingleton PUnit)
    exact ⟨(e₁.trans e₂.symm).trans (LinearEquiv.ofSubsingleton _ _)⟩
  · let i₀ : Finset.antidiagonal (j + 1) := ⟨(1, j), Finset.mem_antidiagonal.2 (Nat.add_comm 1 j)⟩
    obtain ⟨e₃⟩ := nonempty_directSum_equiv (R := R) (fun x : Finset.antidiagonal (j + 1) =>
      ReducedHomology R (points (D + 1)) x.1.1 ⊗[R] ReducedHomology R L x.1.2) i₀ (by
        rintro ⟨⟨p, q⟩, hx⟩ hne
        have hx : p + q = j + 1 := Finset.mem_antidiagonal.1 hx
        rcases p with - | - | p
        · infer_instance
        · refine (hne (Subtype.ext (Prod.ext rfl ?_))).elim
          change q = j
          omega
        · infer_instance)
    have e₄ : (ReducedHomology R (points (D + 1)) 1 ⊗[R] ReducedHomology R L j) ≃ₗ[R]
        (Fin D → ReducedHomology R L j) :=
      ((TensorProduct.congr h₁ (LinearEquiv.refl R _)).trans (TensorProduct.comm R _ _)).trans
        (TensorProduct.piScalarRight R R _ (Fin D))
    exact ⟨(e₁.trans e₂.symm).trans (e₃.trans e₄)⟩

/-- **The homology of a suspension.** The complex may have no faces. -/
theorem nonempty_homology_augmentedChains_suspension_equiv (L : PreAbstractSimplicialComplex β)
    (j : ℕ) : Nonempty ((augmentedChains R (suspension L)).homology j ≃ₗ[R]
      degreeShift (fun i => (augmentedChains R L).homology i) j) := by
  classical
  let f : β ⊕ Bool ≃ Fin 2 ⊕ β :=
    (Equiv.sumComm β Bool).trans (finTwoEquiv.symm.sumCongr (Equiv.refl β))
  have hmap : (suspension L).map f = (points 2).join L := by
    refine SetLike.ext fun s => ?_
    have h₁ : s ∈ (suspension L).map f ↔ s.image f.symm ∈ suspension L := by
      rw [mem_map_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rwa [Finset.image_image, f.symm_comp_self, Finset.image_id]
      · intro h
        exact ⟨_, h, by rw [Finset.image_image, f.self_comp_symm, Finset.image_id]⟩
    have hl : (s.image f.symm).toLeft = s.toRight := by
      ext x
      simp [f]
    have hr : (s.image f.symm).toRight = s.toLeft.image finTwoEquiv := by
      ext x
      simp [f]
    have key (t : Finset (Fin 2)) :
        (t.image finTwoEquiv = {false} ∨ t.image finTwoEquiv = {true}) ↔ ∃ i, t = {i} := by
      revert t
      decide
    rw [h₁, suspension, PreAbstractSimplicialComplex.mem_join_iff,
      PreAbstractSimplicialComplex.mem_join_iff, hl, hr, Finset.image_nonempty,
      Finset.image_eq_empty, mem_sphereZero, key, mem_points]
    exact and_congr_right fun _ => And.comm
  obtain ⟨e₁⟩ := nonempty_homology_augmentedChains_map_equiv (R := R) f.injective (suspension L) j
  rw [hmap] at e₁
  obtain ⟨e₂⟩ := nonempty_homology_augmentedChains_points_join_equiv (R := R) 1 L j
  exact ⟨(e₁.trans e₂).trans (LinearEquiv.funUnique (Fin 1) R _)⟩

/-- **The homology of the iterated suspensions** `Σ^n L`. The complex `L` may have no faces. -/
theorem nonempty_homology_augmentedChains_iterSuspension_equiv
    (L : PreAbstractSimplicialComplex β) (n : ℕ) : ∀ j,
      Nonempty ((augmentedChains R (iterSuspension L n)).homology j ≃ₗ[R]
        iterDegreeShift (fun i => (augmentedChains R L).homology i) n j) := by
  induction n with
  | zero => exact fun j => ⟨LinearEquiv.refl _ _⟩
  | succ n ih =>
    intro j
    obtain ⟨e⟩ := nonempty_homology_augmentedChains_suspension_equiv (R := R)
      (iterSuspension L n) j
    rcases j with - | j
    · exact ⟨e⟩
    · obtain ⟨e'⟩ := ih j
      exact ⟨e.trans e'⟩

end Points

end TopComb
