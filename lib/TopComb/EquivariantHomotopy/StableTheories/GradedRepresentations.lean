module

public import TopComb.EquivariantHomotopy.StableLocalization.RepresentationClasses
public import TopComb.EquivariantHomotopy.Stable.Graded
public import TopComb.EquivariantHomotopy.StableTheory.StableExact

/-!
# Sums of a complex representation and a trivial real representation

For the grading of a stable equivariant theory over `R(G) × ℤ` one needs spheres `S^{V ⊕ ℝⁿ}` with a
complex representation `V` of `G` and `n ∈ ℕ`. An isomorphism `(V ⊕ ℝᵃ) ⊕ (W ⊕ ℝᵇ) ≅ Z ⊕ ℝ^{a+b}`
is called admissible if it is the sum of a complex isomorphism `V ⊕ W ≅ Z` and of the standard
isomorphism `ℝᵃ ⊕ ℝᵇ ≅ ℝ^{a+b}`.

* `GradedRep`, `GradedRep.Space`: the pairs `(V, n)` and the real representations `V ⊕ ℝⁿ`;
* `SumIso`, `SumIso.lin`: the admissible isomorphisms;
* `SumIso.exists_assoc`, `SumIso.exists_middle`, `SumIso.exists_swap`: composites of admissible
  isomorphisms;
* `SumIso.homotopic_map`, `SumIso.homotopic_inv`: two admissible isomorphisms with the same source
  and target give `G`-homotopic maps of spheres. This holds since the complex equivariant
  isomorphisms form a path connected space; see T. tom Dieck, *Transformation Groups*, de Gruyter,
  1987, p. 140.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint TauCeti

namespace TopComb

variable {G : Type*} [Group G]

/-! ### Trivial representations -/

/-- The standard isomorphism `ℝᵃ ⊕ ℝᵇ ≅ ℝᶜ` for `a + b = c`. -/
def joinCoord (G : Type*) {a b c : ℕ} (h : a + b = c) :
    (TrivialRep G a × TrivialRep G b) ≃ₗ[ℝ] TrivialRep G c :=
  (trivialSum G a b).trans (LinearEquiv.funCongrLeft ℝ ℝ (finCongr h.symm))

omit [Group G] in
theorem joinCoord_apply {a b c : ℕ} (h : a + b = c) (s : TrivialRep G a) (t : TrivialRep G b)
    (i : Fin c) : joinCoord G h (s, t) i =
      if h' : i.1 < a then s ⟨i.1, h'⟩ else t ⟨i.1 - a, by omega⟩ := by
  subst h
  change Sum.elim s t (finSumFinEquiv.symm i) = _
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · rw [finSumFinEquiv_symm_apply_castAdd, dite_eq_left (by simp)]
    rfl
  · rw [finSumFinEquiv_symm_apply_natAdd, dite_eq_right (by simp)]
    exact congrArg t (Fin.ext (by simp))

omit [Group G] in
/-- **Associativity** of the standard isomorphisms. -/
theorem joinCoord_assoc {a b c d e f : ℕ} (h : b + c = d) (h' : a + d = f) (k : a + b = e)
    (k' : e + c = f) (r : TrivialRep G a) (s : TrivialRep G b) (t : TrivialRep G c) :
    joinCoord G k' (joinCoord G k (r, s), t) = joinCoord G h' (r, joinCoord G h (s, t)) := by
  funext i
  rw [joinCoord_apply, joinCoord_apply]
  by_cases h1 : i.1 < a
  · rw [dite_eq_left (by omega), dite_eq_left h1, joinCoord_apply, dite_eq_left h1]
  · rw [dite_eq_right h1, joinCoord_apply]
    by_cases h2 : i.1 < e
    · rw [dite_eq_left h2, joinCoord_apply, dite_eq_right h1, dite_eq_left (by simp only; omega)]
    · rw [dite_eq_right h2, dite_eq_right (by simp only; omega)]
      exact congrArg t (Fin.ext (by simp only; omega))

/-! ### Paths of isomorphisms -/

section Path

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction G U] [DistribMulAction G V]
  [DistribMulAction G W] {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}

/-- Isomorphisms `U ⊕ V ≅ W` which are connected by a path of equivariant isomorphisms give
homotopic maps `S^U ∧ S^V ∧ X → S^W ∧ X`. -/
theorem homotopic_sphereSumMap (hx₀ : ∀ g : G, g • x₀ = x₀) (φ φ' : (U × V) ≃ₗ[ℝ] W)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (hφ' : ∀ (g : G) p, φ' (g • p) = g • φ' p)
    (E : I → W ≃ₗ[ℝ] W) (hE : Continuous fun p : I × W ↦ E p.1 p.2)
    (hEG : ∀ t (g : G) w, E t (g • w) = g • E t w) (hE0 : ∀ w, E 0 w = w)
    (hE1 : ∀ p, E 1 (φ p) = φ' p) :
    PointedEquivariantHomotopic (sphereSumMap hx₀ φ hφ) (sphereSumMap hx₀ φ' hφ') := by
  let F := sphereSumMap hx₀ φ hφ
  have h1 : ∀ z, linSmash hx₀ (E 1) (F.1 z) = (sphereSumMap hx₀ φ' hφ').1 z := by
    intro z
    induction z using smash₂_induction with
    | h a b x =>
      refine (congrArg (linSmash hx₀ (E 1)) (sphereSumHomeomorph_mk hx₀ φ a b x)).trans
        ((linSmash_mk _ _ _).trans (Eq.trans ?_ (sphereSumHomeomorph_mk hx₀ φ' a b x).symm))
      refine congrArg (Smash.mk · x) ?_
      cases a with
      | infty => rfl
      | coe a =>
        cases b with
        | infty => rfl
        | coe b => exact congrArg OnePoint.some (hE1 (a, b))
  have h2 : Continuous fun p : I × RepSuspension₂ G U V hx₀ ↦ linSmash hx₀ (E p.1) (F.1 p.2) := by
    let A : I × RepSuspension G W hx₀ → RepSuspension G W hx₀ := fun p ↦ linSmash hx₀ (E p.1) p.2
    have hA : Continuous A := continuous_linSmash_family E hE
    have hB : Continuous fun p : I × RepSuspension₂ G U V hx₀ ↦ A (p.1, F.1 p.2) := by
      clear_value A
      exact hA.comp (continuous_fst.prodMk (F.1.continuous.comp continuous_snd))
    exact hB
  have h3 : ∀ t (g : G) z, linSmash hx₀ (E t) (F.1 (g • z)) = g • linSmash hx₀ (E t) (F.1 z) :=
    fun t g z ↦ by rw [F.1.map_smul, linSmash_smul _ (hEG t)]
  have h4 : ∀ z, linSmash hx₀ (E 0) (F.1 z) = F.1 z := fun z ↦ linSmash_eq_self (E 0) hE0 _
  have h5 : ∀ t, linSmash hx₀ (E t) (F.1 Smash.base) = Smash.base := fun t ↦ by
    rw [F.2, linSmash_base]
  exact ⟨{
    toFun := fun p ↦ linSmash hx₀ (E p.1) (F.1 p.2)
    continuous_toFun := h2
    map_zero_left := h4
    map_one_left := h1
    prop' := h3 }, h5⟩

end Path

/-! ### Sums of complex and trivial representations -/

/-- A pair `(V, n)` of a complex representation `V` of `G` and `n ∈ ℕ`. It stands for the real
representation `V ⊕ ℝⁿ`. -/
structure GradedRep (G : Type*) [Group G] where
  /-- The complex representation. -/
  rep : ComplexRep G
  /-- The dimension of the trivial representation. -/
  n : ℕ

/-- The real representation `V ⊕ ℝⁿ`. -/
abbrev GradedRep.Space (A : GradedRep G) : Type := A.rep × TrivialRep G A.n

/-- **An admissible isomorphism** `(V ⊕ ℝᵃ) ⊕ (W ⊕ ℝᵇ) ≅ Z ⊕ ℝᶜ`: an isomorphism `V ⊕ W ≅ Z` of
complex representations and the equality `a + b = c`. -/
structure SumIso (A B C : GradedRep G) where
  /-- The complex isomorphism. -/
  toEquiv : (A.rep × B.rep) ≃ₗ[ℂ] C.rep
  map_smul : ∀ (g : G) p, toEquiv (g • p) = g • toEquiv p
  n_eq : A.n + B.n = C.n

namespace SumIso

variable {A B C A' B' C' D E : GradedRep G}

/-- The isomorphism of real representations given by an admissible isomorphism. -/
def lin (φ : SumIso A B C) : (A.Space × B.Space) ≃ₗ[ℝ] C.Space :=
  (LinearEquiv.prodProdProdComm ℝ A.rep (TrivialRep G A.n) B.rep (TrivialRep G B.n)).trans
    ((φ.toEquiv.restrictScalars ℝ).prodCongr (joinCoord G φ.n_eq))

theorem lin_apply (φ : SumIso A B C) (a : A.Space) (b : B.Space) :
    φ.lin (a, b) = (φ.toEquiv (a.1, b.1), joinCoord G φ.n_eq (a.2, b.2)) := rfl

theorem lin_smul (φ : SumIso A B C) (g : G) (p : A.Space × B.Space) :
    φ.lin (g • p) = g • φ.lin p :=
  Prod.ext (φ.map_smul g (p.1.1, p.2.1)) rfl

/-- The sum of two pairs. -/
def sum (A B : GradedRep G) : GradedRep G := ⟨A.rep.prod B.rep, A.n + B.n⟩

/-- The admissible isomorphism onto the sum. -/
def toSum (A B : GradedRep G) : SumIso A B (sum A B) := ⟨.refl ℂ _, fun _ _ ↦ rfl, rfl⟩

theorem nonempty_iff : Nonempty (SumIso A B C) ↔
    ComplexRep.IsIsomorphic (A.rep.prod B.rep) C.rep ∧ A.n + B.n = C.n :=
  ⟨fun ⟨φ⟩ ↦ ⟨⟨φ.toEquiv, φ.map_smul⟩, φ.n_eq⟩, fun ⟨⟨e, he⟩, h⟩ ↦ ⟨⟨e, he, h⟩⟩⟩

/-- For `A ⊕ B ≅ C` and `A' ⊕ C ≅ D` and `A' ⊕ A ≅ E` there is an admissible isomorphism
`E ⊕ B ≅ D` which corresponds to the composite. -/
theorem exists_assoc (φ : SumIso A B C) (φ' : SumIso A' C D) (κ : SumIso A' A E) :
    ∃ χ : SumIso E B D, ∀ a' a b, χ.lin (κ.lin (a', a), b) = φ'.lin (a', φ.lin (a, b)) := by
  refine ⟨⟨(κ.toEquiv.symm.prodCongr (.refl ℂ B.rep)).trans
    ((LinearEquiv.prodAssoc ℂ A'.rep A.rep B.rep).trans
      (((LinearEquiv.refl ℂ A'.rep).prodCongr φ.toEquiv).trans φ'.toEquiv)), fun g p ↦ ?_, ?_⟩,
    fun a' a b ↦ Prod.ext ?_ ?_⟩
  · obtain ⟨e, b⟩ := p
    obtain ⟨⟨a', a⟩, rfl⟩ := κ.toEquiv.surjective e
    change φ'.toEquiv ((κ.toEquiv.symm (g • κ.toEquiv (a', a))).1,
      φ.toEquiv ((κ.toEquiv.symm (g • κ.toEquiv (a', a))).2, g • b)) =
        g • φ'.toEquiv ((κ.toEquiv.symm (κ.toEquiv (a', a))).1,
          φ.toEquiv ((κ.toEquiv.symm (κ.toEquiv (a', a))).2, b))
    rw [← κ.map_smul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ← φ'.map_smul]
    exact congrArg (fun c ↦ φ'.toEquiv (g • a', c)) (φ.map_smul g (a, b))
  · have h1 := φ.n_eq
    have h2 := φ'.n_eq
    have h3 := κ.n_eq
    omega
  · change φ'.toEquiv ((κ.toEquiv.symm (κ.toEquiv (a'.1, a.1))).1,
      φ.toEquiv ((κ.toEquiv.symm (κ.toEquiv (a'.1, a.1))).2, b.1)) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  · refine joinCoord_assoc φ.n_eq φ'.n_eq κ.n_eq ?_ a'.2 a.2 b.2
    rw [← φ'.n_eq, ← φ.n_eq, ← κ.n_eq, add_assoc]

/-- For `A ⊕ B ≅ C`, `B ⊕ E ≅ B'` and `C ⊕ E ≅ C'` there is an admissible isomorphism
`A ⊕ B' ≅ C'` which corresponds to the composite. -/
theorem exists_middle (ψ : SumIso A B C) (μ : SumIso B E B') (μ' : SumIso C E C') :
    ∃ χ : SumIso A B' C', ∀ a b e, χ.lin (a, μ.lin (b, e)) = μ'.lin (ψ.lin (a, b), e) := by
  refine ⟨⟨((LinearEquiv.refl ℂ A.rep).prodCongr μ.toEquiv.symm).trans
    ((LinearEquiv.prodAssoc ℂ A.rep B.rep E.rep).symm.trans
      ((ψ.toEquiv.prodCongr (.refl ℂ E.rep)).trans μ'.toEquiv)), fun g p ↦ ?_, ?_⟩,
    fun a b e ↦ Prod.ext ?_ ?_⟩
  · obtain ⟨a, b'⟩ := p
    obtain ⟨⟨b, e⟩, rfl⟩ := μ.toEquiv.surjective b'
    change μ'.toEquiv (ψ.toEquiv (g • a, (μ.toEquiv.symm (g • μ.toEquiv (b, e))).1),
      (μ.toEquiv.symm (g • μ.toEquiv (b, e))).2) =
        g • μ'.toEquiv (ψ.toEquiv (a, (μ.toEquiv.symm (μ.toEquiv (b, e))).1),
          (μ.toEquiv.symm (μ.toEquiv (b, e))).2)
    rw [← μ.map_smul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ← μ'.map_smul]
    exact congrArg (fun c ↦ μ'.toEquiv (c, g • e)) (ψ.map_smul g (a, b))
  · have h1 := ψ.n_eq
    have h2 := μ.n_eq
    have h3 := μ'.n_eq
    omega
  · change μ'.toEquiv (ψ.toEquiv (a.1, (μ.toEquiv.symm (μ.toEquiv (b.1, e.1))).1),
      (μ.toEquiv.symm (μ.toEquiv (b.1, e.1))).2) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  · refine (joinCoord_assoc μ.n_eq ?_ ψ.n_eq μ'.n_eq a.2 b.2 e.2).symm
    rw [← μ'.n_eq, ← ψ.n_eq, ← μ.n_eq, add_assoc]

/-- For `A ⊕ B ≅ C`, `C ⊕ F ≅ D` and `A ⊕ F ≅ E`, where `F` is a complex representation, there is
an admissible isomorphism `E ⊕ B ≅ D` which corresponds to the exchange of `B` and `F`. -/
theorem exists_swap {F : GradedRep G} (hF : F.n = 0) (φ : SumIso A B C) (φ' : SumIso C F D)
    (κ : SumIso A F E) : ∃ χ : SumIso E B D, ∀ a b f,
      χ.lin (κ.lin (a, f), b) = φ'.lin (φ.lin (a, b), f) := by
  refine ⟨⟨(κ.toEquiv.symm.prodCongr (.refl ℂ B.rep)).trans
    ((LinearEquiv.prodAssoc ℂ A.rep F.rep B.rep).trans
      (((LinearEquiv.refl ℂ A.rep).prodCongr (LinearEquiv.prodComm ℂ F.rep B.rep)).trans
        ((LinearEquiv.prodAssoc ℂ A.rep B.rep F.rep).symm.trans
          ((φ.toEquiv.prodCongr (.refl ℂ F.rep)).trans φ'.toEquiv)))), fun g p ↦ ?_, ?_⟩,
    fun a b f ↦ Prod.ext ?_ ?_⟩
  · obtain ⟨e, b⟩ := p
    obtain ⟨⟨a, f⟩, rfl⟩ := κ.toEquiv.surjective e
    change φ'.toEquiv (φ.toEquiv ((κ.toEquiv.symm (g • κ.toEquiv (a, f))).1, g • b),
      (κ.toEquiv.symm (g • κ.toEquiv (a, f))).2) =
        g • φ'.toEquiv (φ.toEquiv ((κ.toEquiv.symm (κ.toEquiv (a, f))).1, b),
          (κ.toEquiv.symm (κ.toEquiv (a, f))).2)
    rw [← κ.map_smul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ← φ'.map_smul]
    exact congrArg (fun c ↦ φ'.toEquiv (c, g • f)) (φ.map_smul g (a, b))
  · rw [← φ'.n_eq, ← φ.n_eq, ← κ.n_eq, add_right_comm]
  · change φ'.toEquiv (φ.toEquiv ((κ.toEquiv.symm (κ.toEquiv (a.1, f.1))).1, b.1),
      (κ.toEquiv.symm (κ.toEquiv (a.1, f.1))).2) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  · have h1 := φ.n_eq
    have h2 := κ.n_eq
    have h4 : E.n + B.n = D.n := by rw [← φ'.n_eq, ← φ.n_eq, ← κ.n_eq, add_right_comm]
    change joinCoord G h4 (joinCoord G κ.n_eq (a.2, f.2), b.2) =
      joinCoord G φ'.n_eq (joinCoord G φ.n_eq (a.2, b.2), f.2)
    funext i
    have h3 := φ'.n_eq
    rw [joinCoord_apply, joinCoord_apply]
    by_cases hi : i.1 < A.n
    · rw [dite_eq_left (by omega), dite_eq_left (by omega), joinCoord_apply, joinCoord_apply,
        dite_eq_left hi, dite_eq_left hi]
    · rw [dite_eq_right (by omega), dite_eq_left (by omega), joinCoord_apply, dite_eq_right hi]
      exact congrArg b.2 (Fin.ext (by simp only; omega))

/-! ### Homotopies -/

section Homotopy

variable {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- Two admissible isomorphisms are connected by a path of equivariant isomorphisms. -/
theorem exists_path (φ φ' : SumIso A B C) : ∃ E : I → C.Space ≃ₗ[ℝ] C.Space,
    (Continuous fun p : I × C.Space ↦ E p.1 p.2) ∧ (∀ t (g : G) w, E t (g • w) = g • E t w) ∧
      (∀ w, E 0 w = w) ∧ ∀ p, E 1 (φ.lin p) = φ'.lin p := by
  let ρ : Representation ℂ G C.rep := Representation.ofDistribMulAction ℂ G C.rep
  let e : C.rep ≃ₗ[ℂ] C.rep := φ.toEquiv.symm.trans φ'.toEquiv
  have he : ∀ (g : G) w, e (g • w) = g • e w := fun g w ↦ by
    obtain ⟨p, rfl⟩ := φ.toEquiv.surjective w
    change φ'.toEquiv (φ.toEquiv.symm (g • φ.toEquiv p)) =
      g • φ'.toEquiv (φ.toEquiv.symm (φ.toEquiv p))
    rw [← φ.map_smul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, φ'.map_smul]
  obtain ⟨H, H0, H1, H2⟩ := exists_equivariant_linearEquiv_homotopy ρ ρ (.refl ℂ C.rep) e
    (fun _ _ ↦ rfl) he
  choose E hE hEG using H2
  refine ⟨fun t ↦ ((E t).restrictScalars ℝ).prodCongr (.refl ℝ _), ?_, fun t g w ↦
    Prod.ext (hEG t g w.1) rfl, fun w ↦ Prod.ext ((hE 0 w.1).symm.trans (H0 w.1)) rfl, fun p ↦
      Prod.ext ((hE 1 _).symm.trans ((H1 _).trans ?_)) ?_⟩
  · have h1 : Continuous fun p : I × C.Space ↦ E p.1 p.2.1 :=
      (H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).congr
        fun p ↦ hE p.1 p.2.1
    exact h1.prodMk (continuous_snd.comp continuous_snd)
  · exact congrArg φ'.toEquiv (φ.toEquiv.symm_apply_apply (p.1.1, p.2.1))
  · rfl

/-- **Two admissible isomorphisms** `A ⊕ B ≅ C` **give homotopic maps**
`S^A ∧ S^B ∧ X → S^C ∧ X`. -/
theorem homotopic_map (φ φ' : SumIso A B C) :
    PointedEquivariantHomotopic (sphereSumMap hx₀ φ.lin φ.lin_smul)
      (sphereSumMap hx₀ φ'.lin φ'.lin_smul) := by
  obtain ⟨E, hE, hEG, hE0, hE1⟩ := exists_path φ φ'
  exact homotopic_sphereSumMap hx₀ _ _ _ _ E hE hEG hE0 hE1

/-- Two admissible isomorphisms `A ⊕ B ≅ C` give homotopic maps `S^C ∧ X → S^A ∧ S^B ∧ X`. -/
theorem homotopic_inv (φ φ' : SumIso A B C) :
    PointedEquivariantHomotopic (sphereSumInv hx₀ φ.lin φ.lin_smul)
      (sphereSumInv hx₀ φ'.lin φ'.lin_smul) := by
  have h := (PointedEquivariantHomotopic.refl (sphereSumInv hx₀ φ.lin φ.lin_smul)).comp
    ((homotopic_map hx₀ φ' φ).comp (.refl (sphereSumInv hx₀ φ'.lin φ'.lin_smul)))
  have h1 : (sphereSumInv hx₀ φ.lin φ.lin_smul).comp ((sphereSumMap hx₀ φ'.lin φ'.lin_smul).comp
      (sphereSumInv hx₀ φ'.lin φ'.lin_smul)) = sphereSumInv hx₀ φ.lin φ.lin_smul :=
    Subtype.ext (EquivariantMap.ext fun z ↦ congrArg (sphereSumInv hx₀ φ.lin φ.lin_smul).1
      ((sphereSumHomeomorph hx₀ φ'.lin).apply_symm_apply z))
  have h2 : (sphereSumInv hx₀ φ.lin φ.lin_smul).comp ((sphereSumMap hx₀ φ.lin φ.lin_smul).comp
      (sphereSumInv hx₀ φ'.lin φ'.lin_smul)) = sphereSumInv hx₀ φ'.lin φ'.lin_smul :=
    Subtype.ext (EquivariantMap.ext fun z ↦ (sphereSumHomeomorph hx₀ φ.lin).symm_apply_apply _)
  rwa [h1, h2] at h

end Homotopy

end SumIso

end TopComb
