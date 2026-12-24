module

public import TopComb.EquivariantHomotopy.StableTheories.GradedRepresentations
public import TopComb.EquivariantHomotopy.StableTheories.ShiftMaps

/-!
# Degrees in `R(G) × ℤ` and the groups `ω₀ᴳ(S^U ∧ K; S^V ∧ X)`

Let `G` be a finite group. For a pair `P = (U, V)` of representations `U = U₀ ⊕ ℝᵐ`,
`V = V₀ ⊕ ℝⁿ` with complex representations `U₀`, `V₀` let `|P| = (U₀ - V₀, m - n) ∈ R(G) × ℤ` be its
degree. For pairs `P` and `Q` of the same degree there is a canonical isomorphism

`ω₀ᴳ(S^U ∧ K; S^V ∧ X) ≅ ω₀ᴳ(S^{U'} ∧ K; S^{V'} ∧ X)`

(`DegreePair.transition`), which is determined by the condition that it commutes with all shift
maps (`DegreePair.transition_spec`, `DegreePair.eq_transition`). It exists because the shift maps
do not depend on the choice of the complex isomorphisms (`DegreeHom.shift_eq`). This makes precise
that the groups `ω_aᴳ(K; X)` of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 144, are
defined for elements `a` of `R(G)`.

* `DegreePair.transition_refl`, `DegreePair.transition_trans`: functoriality;
* `DegreePair.transition_map`: naturality in `K` and `X`;
* `DegreePair.pushSum`, `DegreePair.pushSum_transition`: the compatibility with the homeomorphisms
  `S^V ∧ S^E ∧ X ≅ S^{V ⊕ E} ∧ X`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti CategoryTheory

universe u v

namespace TopComb

open PointedGSpace

variable {G : Type v} [Group G]

/-- A pair `(U, V)` of representations `U = U₀ ⊕ ℝᵐ` and `V = V₀ ⊕ ℝⁿ`. -/
abbrev DegreePair (G : Type v) [Group G] : Type _ := GradedRep G × GradedRep G

/-- The group `ω₀ᴳ(S^U ∧ K; S^V ∧ X)` of a pair `P = (U, V)`. -/
abbrev DegreePair.Classes (K X : PointedGSpace.{u} G) (P : DegreePair G) : Type _ :=
  StableClasses (suspBase P.1.Space K.smul_pt) (suspBase P.2.Space X.smul_pt)

/-- A common stabilization `(U, V) → (A ⊕ U, A ⊕ V) ≅ (U', V')` of pairs. -/
structure DegreeHom (P Q : DegreePair G) where
  /-- The representation `A`. -/
  A : GradedRep G
  /-- The isomorphism `A ⊕ U ≅ U'`. -/
  φ : SumIso A P.1 Q.1
  /-- The isomorphism `A ⊕ V ≅ V'`. -/
  ψ : SumIso A P.2 Q.2

instance GradedRep.smulCommClass (A : GradedRep G) : SMulCommClass G ℝ A.Space where
  smul_comm g r a := Prod.ext (smul_comm g (r : ℂ) a.1) rfl

/-- Replace the first summand of an admissible isomorphism by an isomorphic representation. -/
def SumIso.precomp {V V' : ComplexRep G} {n : ℕ} (e : V' ≃ₗ[ℂ] V)
    (he : ∀ (g : G) v, e (g • v) = g • e v) {B C : GradedRep G} (φ : SumIso ⟨V, n⟩ B C) :
    SumIso ⟨V', n⟩ B C where
  toEquiv := (e.prodCongr (.refl ℂ B.rep)).trans φ.toEquiv
  map_smul g p := (congrArg (fun a ↦ φ.toEquiv (a, g • p.2)) (he g p.1)).trans
    (φ.map_smul g (e p.1, p.2))
  n_eq := φ.n_eq

theorem SumIso.precomp_lin {V V' : ComplexRep G} {n : ℕ} (e : V' ≃ₗ[ℂ] V)
    (he : ∀ (g : G) v, e (g • v) = g • e v) {B C : GradedRep G} (φ : SumIso ⟨V, n⟩ B C)
    (a : GradedRep.Space ⟨V', n⟩) (b : B.Space) :
    (φ.precomp e he).lin (a, b) = φ.lin ((e a.1, a.2), b) := rfl

/-- Replace the second summand of an admissible isomorphism by an isomorphic representation. -/
def SumIso.precompRight {V V' : ComplexRep G} {n : ℕ} (e : V' ≃ₗ[ℂ] V)
    (he : ∀ (g : G) v, e (g • v) = g • e v) {B C : GradedRep G} (φ : SumIso B ⟨V, n⟩ C) :
    SumIso B ⟨V', n⟩ C where
  toEquiv := ((LinearEquiv.refl ℂ B.rep).prodCongr e).trans φ.toEquiv
  map_smul g p := (congrArg (fun a ↦ φ.toEquiv (g • p.1, a)) (he g p.2)).trans
    (φ.map_smul g (p.1, e p.2))
  n_eq := φ.n_eq

theorem SumIso.exists_congr {A A' : GradedRep G} (h : ComplexRep.IsIsomorphic A'.rep A.rep)
    (hn : A'.n = A.n) : ∃ k : A'.Space → A.Space, ∀ {B C : GradedRep G} (φ : SumIso A B C),
      ∃ χ : SumIso A' B C, ∀ a b, χ.lin (a, b) = φ.lin (k a, b) := by
  obtain ⟨V, n⟩ := A
  obtain ⟨V', n'⟩ := A'
  obtain rfl : n' = n := hn
  obtain ⟨e, he⟩ := h
  exact ⟨fun a ↦ (e a.1, a.2), fun φ ↦ ⟨φ.precomp e he, φ.precomp_lin e he⟩⟩

/-! ### Shift maps of pairs -/

namespace DegreeHom

variable {P Q R : DegreePair G} {K X : PointedGSpace.{u} G}

variable (K X) in
/-- The shift map of a common stabilization. -/
def shift (D : DegreeHom P Q) : P.Classes K X →+ Q.Classes K X :=
  StableClasses.shift D.φ.lin D.φ.lin_smul D.ψ.lin D.ψ.lin_smul

theorem bijective_shift (D : DegreeHom P Q) : Function.Bijective (D.shift K X) :=
  StableClasses.bijective_shift

/-- **The shift map does not depend on the chosen isomorphisms**, for a finite group `G`. -/
theorem shift_eq [Finite G] (D D' : DegreeHom P Q) : D.shift K X = D'.shift K X := by
  have h1 : ComplexRep.IsIsomorphic D'.A.rep D.A.rep := by
    refine ComplexRep.isIsomorphic_of_repClass_eq (add_right_cancel (b := P.1.rep.repClass) ?_)
    rw [← ComplexRep.repClass_prod, ← ComplexRep.repClass_prod,
      ComplexRep.repClass_congr (U := D'.A.rep.prod P.1.rep) D'.φ.toEquiv D'.φ.map_smul,
      ComplexRep.repClass_congr (U := D.A.rep.prod P.1.rep) D.φ.toEquiv D.φ.map_smul]
  have h2 : D'.A.n = D.A.n := by
    have h3 := D.φ.n_eq
    have h4 := D'.φ.n_eq
    omega
  obtain ⟨k, hk⟩ := SumIso.exists_congr h1 h2
  obtain ⟨φ, hφ⟩ := hk D.φ
  obtain ⟨ψ, hψ⟩ := hk D.ψ
  refine AddMonoidHom.ext fun z ↦ ?_
  refine (StableClasses.shift_congr φ.lin φ.lin_smul ψ.lin ψ.lin_smul
    (fun a ↦ ⟨k a, fun u ↦ hφ a u, fun v ↦ hψ a v⟩) z).trans ?_
  exact StableClasses.shift_eq_of_homotopic _ _ _ _ (SumIso.homotopic_inv _ φ D'.φ)
    (SumIso.homotopic_map _ ψ D'.ψ) z

/-- Common stabilizations can be composed. -/
theorem exists_comp (D : DegreeHom P Q) (D' : DegreeHom Q R) :
    ∃ D'' : DegreeHom P R, ∀ (K X : PointedGSpace.{u} G) z,
      D''.shift K X z = D'.shift K X (D.shift K X z) := by
  let κ := SumIso.toSum D'.A D.A
  obtain ⟨φ, hφ⟩ := SumIso.exists_assoc D.φ D'.φ κ
  obtain ⟨ψ, hψ⟩ := SumIso.exists_assoc D.ψ D'.ψ κ
  refine ⟨⟨_, φ, ψ⟩, fun K X z ↦ (StableClasses.shift_shift φ.lin φ.lin_smul ψ.lin ψ.lin_smul
    (fun e ↦ ?_) z).symm⟩
  obtain ⟨⟨a', a⟩, rfl⟩ := κ.lin.surjective e
  exact ⟨a', a, fun u ↦ hφ a' a u, fun v ↦ hψ a' a v⟩

end DegreeHom

variable [Finite G]

/-- **The degree** `(V, n) ∈ R(G) × ℤ` of the representation `V ⊕ ℝⁿ`. -/
def GradedRep.degree (A : GradedRep G) : repRing ℂ G × ℤ := (A.rep.repClass, A.n)

theorem SumIso.degree_add {A B C : GradedRep G} (φ : SumIso A B C) :
    A.degree + B.degree = C.degree := by
  refine Prod.ext ?_ ?_
  · exact (ComplexRep.repClass_prod _ _).symm.trans
      (ComplexRep.repClass_congr (U := A.rep.prod B.rep) φ.toEquiv φ.map_smul)
  · exact (Nat.cast_add _ _).symm.trans (congrArg (Nat.cast : ℕ → ℤ) φ.n_eq)

theorem SumIso.nonempty_of_degree {A B C : GradedRep G} (h : A.degree + B.degree = C.degree) :
    Nonempty (SumIso A B C) := by
  refine SumIso.nonempty_iff.2 ⟨ComplexRep.isIsomorphic_of_repClass_eq ?_, ?_⟩
  · exact (ComplexRep.repClass_prod _ _).trans (congrArg Prod.fst h)
  · exact Nat.cast_injective (R := ℤ) ((Nat.cast_add _ _).trans (congrArg Prod.snd h))

namespace DegreePair

variable {P Q R : DegreePair G} {K X : PointedGSpace.{u} G}

/-- **The degree** `U - V ∈ R(G) × ℤ` of a pair `(U, V)`. -/
def degree (P : DegreePair G) : repRing ℂ G × ℤ := P.1.degree - P.2.degree

/-- Each element of `R(G) × ℤ` is the degree of a pair. -/
theorem exists_degree_eq (a : repRing ℂ G × ℤ) : ∃ P : DegreePair G, P.degree = a := by
  have h1 : ∀ X : FDRep ℂ G, ∃ V : ComplexRep G, V.repClass = SplitK0.of X := fun X ↦ by
    let _ : DistribMulAction G X :=
      { smul := fun g v ↦ X.ρ g v
        one_smul := fun v ↦ congrArg (fun f : Module.End ℂ X ↦ f v) X.ρ.map_one
        mul_smul := fun g h v ↦ congrArg (fun f : Module.End ℂ X ↦ f v) (X.ρ.map_mul g h)
        smul_zero := fun g ↦ (X.ρ g).map_zero
        smul_add := fun g ↦ (X.ρ g).map_add }
    have : SMulCommClass G ℂ X := ⟨fun g z v ↦ (X.ρ g).map_smul z v⟩
    obtain ⟨M, e, he⟩ := exists_complexModule G X
    refine ⟨⟨M.Space⟩, repRingCharacter_injective (funext fun g ↦ ?_)⟩
    rw [ComplexRep.repRingCharacter_repClass, repRingCharacter_of]
    refine Eq.trans ?_ (LinearMap.trace_conj' (X.ρ g) e)
    refine congrArg _ (LinearMap.ext fun v ↦ ?_)
    change g • v = e (g • e.symm v)
    rw [he, LinearEquiv.apply_symm_apply]
  obtain ⟨X, Y, h⟩ := SplitK0.exists_eq_sub a.1
  obtain ⟨U, hU⟩ := h1 X
  obtain ⟨V, hV⟩ := h1 Y
  refine ⟨(⟨U, a.2.toNat⟩, ⟨V, (-a.2).toNat⟩), Prod.ext ?_ ?_⟩
  · exact (congrArg₂ (· - ·) hU hV).trans h.symm
  · exact Int.toNat_sub_toNat_neg a.2

/-- Two pairs of the same degree have a common stabilization. -/
theorem exists_common (h : P.degree = Q.degree) :
    ∃ N : DegreePair G, Nonempty (DegreeHom P N) ∧ Nonempty (DegreeHom Q N) := by
  let N : DegreePair G := (SumIso.sum Q.2 P.1, SumIso.sum Q.2 P.2)
  have h1 : P.2.degree + Q.1.degree = N.1.degree := by
    rw [← (SumIso.toSum Q.2 P.1).degree_add]
    have h2 : P.1.degree - P.2.degree = Q.1.degree - Q.2.degree := h
    rw [sub_eq_sub_iff_add_eq_add] at h2
    rw [add_comm, ← h2, add_comm]
  have h2 : P.2.degree + Q.2.degree = N.2.degree := by
    rw [← (SumIso.toSum Q.2 P.2).degree_add, add_comm]
  obtain ⟨φ⟩ := SumIso.nonempty_of_degree h1
  obtain ⟨ψ⟩ := SumIso.nonempty_of_degree h2
  exact ⟨N, ⟨⟨Q.2, SumIso.toSum _ _, SumIso.toSum _ _⟩⟩, ⟨⟨P.2, φ, ψ⟩⟩⟩

/-! ### The canonical isomorphisms -/

variable (K X) in
/-- **The canonical isomorphism** of the groups of two pairs of the same degree. -/
def transition (h : P.degree = Q.degree) : P.Classes K X ≃+ Q.Classes K X :=
  let D := (exists_common h).choose_spec.1.some
  let D' := (exists_common h).choose_spec.2.some
  (AddEquiv.ofBijective _ (D.bijective_shift (K := K) (X := X))).trans
    (AddEquiv.ofBijective _ (D'.bijective_shift (K := K) (X := X))).symm

theorem _root_.TopComb.DegreeHom.degree_eq (D : DegreeHom P Q) : P.degree = Q.degree := by
  change P.1.degree - P.2.degree = Q.1.degree - Q.2.degree
  rw [← D.φ.degree_add, ← D.ψ.degree_add]
  abel

/-- **The canonical isomorphisms commute with all shift maps.** -/
theorem transition_spec (h : P.degree = Q.degree) (D : DegreeHom P R) (D' : DegreeHom Q R)
    (z : P.Classes K X) : D'.shift K X (transition K X h z) = D.shift K X z := by
  let N := (exists_common h).choose
  let E : DegreeHom P N := (exists_common h).choose_spec.1.some
  let E' : DegreeHom Q N := (exists_common h).choose_spec.2.some
  have h1 : E'.shift K X (transition K X h z) = E.shift K X z :=
    (AddEquiv.ofBijective _ (E'.bijective_shift (K := K) (X := X))).apply_symm_apply _
  obtain ⟨M, ⟨F⟩, ⟨F'⟩⟩ := exists_common (E.degree_eq.symm.trans D.degree_eq)
  obtain ⟨H, hH⟩ := E.exists_comp F
  obtain ⟨H', hH'⟩ := E'.exists_comp F
  obtain ⟨L, hL⟩ := D.exists_comp F'
  obtain ⟨L', hL'⟩ := D'.exists_comp F'
  refine (F'.bijective_shift (K := K) (X := X)).1 ?_
  rw [← hL', ← hL, L'.shift_eq H', L.shift_eq H, hH', hH, h1]

theorem eq_transition (h : P.degree = Q.degree) (D : DegreeHom P R) (D' : DegreeHom Q R)
    {z : P.Classes K X} {w : Q.Classes K X} (hw : D'.shift K X w = D.shift K X z) :
    w = transition K X h z :=
  (D'.bijective_shift (K := K) (X := X)).1 (hw.trans (transition_spec h D D' z).symm)

theorem transition_refl (h : P.degree = P.degree) (z : P.Classes K X) :
    transition K X h z = z := by
  obtain ⟨N, ⟨D⟩, -⟩ := exists_common h
  exact (eq_transition h D D rfl).symm

theorem transition_trans (h : P.degree = Q.degree) (h' : Q.degree = R.degree) (z : P.Classes K X) :
    transition K X h' (transition K X h z) = transition K X (h.trans h') z := by
  obtain ⟨N, ⟨D⟩, ⟨D'⟩⟩ := exists_common h
  obtain ⟨N', ⟨E⟩, ⟨E'⟩⟩ := exists_common (D'.degree_eq.symm.trans h')
  obtain ⟨H, hH⟩ := D.exists_comp E
  obtain ⟨H', hH'⟩ := D'.exists_comp E
  refine eq_transition _ H E' ?_
  rw [transition_spec h' H' E', hH', hH, transition_spec h D D']

/-- **The canonical isomorphisms are natural** in `K` and `X`. -/
theorem transition_map {K' X' : PointedGSpace.{u} G} (h : P.degree = Q.degree) (α : K' ⟶ K)
    (β : X ⟶ X') (z : P.Classes K X) :
    transition K' X' h (StableClasses.map (repSmashMap K'.smul_pt K.smul_pt P.1.Space (map α))
      (repSmashMap X.smul_pt X'.smul_pt P.2.Space (map β)) z) =
        StableClasses.map (repSmashMap K'.smul_pt K.smul_pt Q.1.Space (map α))
          (repSmashMap X.smul_pt X'.smul_pt Q.2.Space (map β)) (transition K X h z) := by
  obtain ⟨N, ⟨D⟩, ⟨D'⟩⟩ := exists_common h
  refine (eq_transition h D D' ?_).symm
  refine (StableClasses.shift_map _ _ _ _ (map α) (map β) _).trans
    (Eq.trans ?_ (StableClasses.shift_map _ _ _ _ (map α) (map β) _).symm)
  exact congrArg _ (transition_spec h D D' z)

/-! ### Suspensions of `X` -/

/-- An isomorphism of a real representation `E` with one of the representations `V ⊕ ℝⁿ`. -/
structure _root_.TopComb.Marking (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DistribMulAction G E] where
  /-- The pair `(V, n)`. -/
  rep : GradedRep G
  /-- The isomorphism `E ≅ V ⊕ ℝⁿ`. -/
  iso : E ≃ₗ[ℝ] rep.Space
  map_smul : ∀ (g : G) e, iso (g • e) = g • iso e

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DistribMulAction G E] (m : Marking (G := G) E)

/-- The isomorphism `V ⊕ E ≅ N` given by an admissible isomorphism. -/
def _root_.TopComb.Marking.lin {V N : GradedRep G} (μ : SumIso V m.rep N) :
    (V.Space × E) ≃ₗ[ℝ] N.Space :=
  ((LinearEquiv.refl ℝ V.Space).prodCongr m.iso).trans μ.lin

omit [Finite G] [FiniteDimensional ℝ E] in
theorem _root_.TopComb.Marking.lin_smul {V N : GradedRep G} (μ : SumIso V m.rep N) (g : G)
    (p : V.Space × E) : m.lin μ (g • p) = g • m.lin μ p :=
  (congrArg (fun e ↦ μ.lin (g • p.1, e)) (m.map_smul g p.2)).trans (μ.lin_smul g (p.1, m.iso p.2))

variable (K X) in
/-- **The isomorphism** `ω₀ᴳ(S^U ∧ K; S^V ∧ S^E ∧ X) ≅ ω₀ᴳ(S^U ∧ K; S^N ∧ X)` of an isomorphism
`V ⊕ E ≅ N`. -/
def pushSum (U : GradedRep G) {V N : GradedRep G} (μ : SumIso V m.rep N) :
    Classes K ((suspension E).obj X) (U, V) ≃+ Classes K X (U, N) :=
  AddEquiv.ofBijective (StableClasses.mapHom (.id G Smash.base)
    (sphereSumMap X.smul_pt (m.lin μ) (m.lin_smul μ)))
    (StableClasses.bijective_map _ _ (.id G Smash.base) (sphereSumInv X.smul_pt (m.lin μ)
      (m.lin_smul μ)) (fun _ ↦ rfl) (fun _ ↦ rfl) (Homeomorph.symm_apply_apply _)
        (Homeomorph.apply_symm_apply _))

omit [Finite G] in
theorem pushSum_apply (U : GradedRep G) {V N : GradedRep G} (μ : SumIso V m.rep N)
    (z : Classes K ((suspension E).obj X) (U, V)) : pushSum K X m U μ z =
      StableClasses.map (.id G Smash.base)
        (sphereSumMap X.smul_pt (m.lin μ) (m.lin_smul μ)) z := rfl

/-- **The canonical isomorphisms are compatible with the isomorphisms** `V ⊕ E ≅ N`. -/
theorem pushSum_transition {U U' V V' N N' : GradedRep G} (μ : SumIso V m.rep N)
    (μ' : SumIso V' m.rep N') (h : degree (U, V) = degree (U', V'))
    (h' : degree (U, N) = degree (U', N')) (z : Classes K ((suspension E).obj X) (U, V)) :
    pushSum K X m U' μ' (transition K ((suspension E).obj X) h z) =
      transition K X h' (pushSum K X m U μ z) := by
  obtain ⟨⟨N₀, N₁⟩, ⟨D⟩, ⟨D'⟩⟩ := exists_common h
  let ν := SumIso.toSum N₁ m.rep
  obtain ⟨χ, hχ⟩ := SumIso.exists_middle D.ψ μ ν
  obtain ⟨χ', hχ'⟩ := SumIso.exists_middle D'.ψ μ' ν
  let F : DegreeHom (U, N) (N₀, SumIso.sum N₁ m.rep) := ⟨D.A, D.φ, χ⟩
  let F' : DegreeHom (U', N') (N₀, SumIso.sum N₁ m.rep) := ⟨D'.A, D'.φ, χ'⟩
  refine eq_transition h' F F' ?_
  have h1 := StableClasses.map_sphereSumMap_shift (hk₀ := K.smul_pt) (hx₀ := X.smul_pt)
    D.φ.lin D.φ.lin_smul D.ψ.lin D.ψ.lin_smul (hμ := m.lin_smul μ) (hμ' := m.lin_smul ν)
    χ.lin χ.lin_smul (fun a v e ↦ hχ a v (m.iso e)) z
  have h2 := StableClasses.map_sphereSumMap_shift (hk₀ := K.smul_pt) (hx₀ := X.smul_pt)
    D'.φ.lin D'.φ.lin_smul D'.ψ.lin D'.ψ.lin_smul (hμ := m.lin_smul μ') (hμ' := m.lin_smul ν)
    χ'.lin χ'.lin_smul (fun a v e ↦ hχ' a v (m.iso e)) (transition K _ h z)
  refine h2.symm.trans (Eq.trans (congrArg _ ?_) h1)
  exact transition_spec h D D' z

end DegreePair

end TopComb
