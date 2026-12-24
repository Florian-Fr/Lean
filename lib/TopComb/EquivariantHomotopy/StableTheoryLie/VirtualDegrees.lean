module

public import TopComb.EquivariantHomotopy.StableTheoryLie.RepresentationGroup
public import TopComb.EquivariantHomotopy.StableTheoryLie.ShiftMaps

/-!
# Degrees in `R(G) × ℤ` for a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group, and let `R` be the Grothendieck group
`TopComb.AdmissibleReps.RepGroup 𝒜`. For a pair `P = (U, V)` of representations `U = U₀ ⊕ ℝᵐ`,
`V = V₀ ⊕ ℝⁿ` with `U₀, V₀ ∈ 𝒜` let `|P| = (U₀ - V₀, m - n) ∈ R × ℤ` be its degree. For pairs `P`
    and
`Q` of the same degree there is a canonical isomorphism

`ω₀ᴳ(S^U ∧ K; S^V ∧ X) ≅ ω₀ᴳ(S^{U'} ∧ K; S^{V'} ∧ X)`

(`TopComb.DegreePairOver.transition`), which is determined by the condition that it commutes with
all shift maps. This makes precise that the groups `ω_aᴳ(K; X)` of T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, p. 144, are defined for elements `a` of `R(G)`. The cancellation law for
representations is not used: the shift maps of `A` and `A'` with `A ⊕ U ≅ A' ⊕ U` are compared after
a further shift by `U` (`TopComb.DegreeHomOver.shift_eq`).

* `DegreePairOver.transition_refl`, `DegreePairOver.transition_trans`: functoriality;
* `DegreePairOver.transition_map`: naturality in `K` and `X`;
* `DegreePairOver.pushSum`, `DegreePairOver.pushSum_transition`: the compatibility with the
  homeomorphisms `S^V ∧ S^E ∧ X ≅ S^{V ⊕ E} ∧ X`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint TauCeti CategoryTheory

universe u v

namespace TopComb

open PointedGSpace

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G}

/-- A pair `(V, n)` of a representation `V` of the class `𝒜` and `n ∈ ℕ`. It stands for the real
representation `V ⊕ ℝⁿ`. -/
structure GradedRepOver (𝒜 : AdmissibleReps G) extends GradedRep G where
  mem : rep ∈ 𝒜

/-- **An admissible isomorphism** `(V ⊕ ℝᵃ) ⊕ (W ⊕ ℝᵇ) ≅ Z ⊕ ℝᶜ` for representations of the class
`𝒜`. -/
abbrev SumIsoOver (A B C : GradedRepOver 𝒜) : Type :=
  SumIso A.toGradedRep B.toGradedRep C.toGradedRep

namespace GradedRepOver

/-- The direct sum of two pairs. -/
def sum (A B : GradedRepOver 𝒜) : GradedRepOver 𝒜 where
  toGradedRep := SumIso.sum A.1 B.1
  mem := AdmissibleReps.prod_mem A.mem B.mem

/-- The standard isomorphism onto the direct sum. -/
def toSum (A B : GradedRepOver 𝒜) : SumIsoOver A B (sum A B) := SumIso.toSum A.1 B.1

theorem memReal (A : GradedRepOver 𝒜) : AdmissibleReps.MemReal 𝒜 A.Space :=
  (AdmissibleReps.memReal_of_mem A.mem).prod (AdmissibleReps.memReal_trivialRep A.n)

end GradedRepOver

/-- A pair `(U, V)` of representations `U = U₀ ⊕ ℝᵐ` and `V = V₀ ⊕ ℝⁿ` with `U₀, V₀ ∈ 𝒜`. -/
abbrev DegreePairOver (𝒜 : AdmissibleReps G) : Type _ := GradedRepOver 𝒜 × GradedRepOver 𝒜

/-- The group `ω₀ᴳ(S^U ∧ K; S^V ∧ X)` over the class `𝒜` of a pair `P = (U, V)`. -/
abbrev DegreePairOver.Classes (K X : PointedGSpace.{u} G) (P : DegreePairOver 𝒜) : Type _ :=
  StableClassesOver 𝒜 (suspBase P.1.Space K.smul_pt) (suspBase P.2.Space X.smul_pt)

/-- A common stabilization `(U, V) → (A ⊕ U, A ⊕ V) ≅ (U', V')` of pairs. -/
structure DegreeHomOver (P Q : DegreePairOver 𝒜) where
  /-- The representation `A`. -/
  A : GradedRepOver 𝒜
  /-- The isomorphism `A ⊕ U ≅ U'`. -/
  φ : SumIsoOver A P.1 Q.1
  /-- The isomorphism `A ⊕ V ≅ V'`. -/
  ψ : SumIsoOver A P.2 Q.2

/-! ### Shift maps of pairs -/

namespace DegreeHomOver

variable {P Q R : DegreePairOver 𝒜} {K X : PointedGSpace.{u} G}

variable (K X) in
/-- The shift map of a common stabilization. -/
def shift (D : DegreeHomOver P Q) : P.Classes K X →+ Q.Classes K X :=
  StableClassesOver.shift D.φ.lin D.φ.lin_smul D.ψ.lin D.ψ.lin_smul

theorem bijective_shift (D : DegreeHomOver P Q) : Function.Bijective (D.shift K X) :=
  StableClassesOver.bijective_shift D.A.memReal

theorem shift_eq_of_isIsomorphic (D D' : DegreeHomOver P Q)
    (h1 : ComplexRep.IsIsomorphic D'.A.rep D.A.rep) : D.shift K X = D'.shift K X := by
  have h2 : D'.A.n = D.A.n := by
    have h3 := D.φ.n_eq
    have h4 := D'.φ.n_eq
    omega
  obtain ⟨k, hk⟩ := SumIso.exists_congr h1 h2
  obtain ⟨φ, hφ⟩ := hk D.φ
  obtain ⟨ψ, hψ⟩ := hk D.ψ
  refine AddMonoidHom.ext fun z ↦ ?_
  refine (StableClassesOver.shift_congr φ.lin φ.lin_smul ψ.lin ψ.lin_smul
    (fun a ↦ ⟨k a, fun u ↦ hφ a u, fun v ↦ hψ a v⟩) z).trans ?_
  exact StableClassesOver.shift_eq_of_homotopic _ _ _ _ (SumIso.homotopic_inv _ φ D'.φ)
    (SumIso.homotopic_map _ ψ D'.ψ) z

/-- Common stabilizations can be composed. -/
theorem exists_comp (D : DegreeHomOver P Q) (D' : DegreeHomOver Q R) :
    ∃ D'' : DegreeHomOver P R, D''.A = GradedRepOver.sum D'.A D.A ∧
      ∀ (K X : PointedGSpace.{u} G) z, D''.shift K X z = D'.shift K X (D.shift K X z) := by
  let κ := SumIso.toSum D'.A.toGradedRep D.A.toGradedRep
  obtain ⟨φ, hφ⟩ := SumIso.exists_assoc D.φ D'.φ κ
  obtain ⟨ψ, hψ⟩ := SumIso.exists_assoc D.ψ D'.ψ κ
  refine ⟨⟨GradedRepOver.sum D'.A D.A, φ, ψ⟩, rfl, fun K X z ↦
    (StableClassesOver.shift_shift φ.lin φ.lin_smul ψ.lin ψ.lin_smul (fun e ↦ ?_) z).symm⟩
  obtain ⟨⟨a', a⟩, rfl⟩ := κ.lin.surjective e
  exact ⟨a', a, fun u ↦ hφ a' a u, fun v ↦ hψ a' a v⟩

/-- **The shift map does not depend on the chosen isomorphisms.** If `A ⊕ U ≅ U' ≅ A' ⊕ U`, then the
shift maps for `A` and `A'` agree after the shift by `U`, since `U ⊕ A ≅ U ⊕ A'`. -/
theorem shift_eq (D D' : DegreeHomOver P Q) : D.shift K X = D'.shift K X := by
  let E : DegreeHomOver Q (GradedRepOver.sum P.1 Q.1, GradedRepOver.sum P.1 Q.2) :=
    ⟨P.1, SumIso.toSum _ _, SumIso.toSum _ _⟩
  obtain ⟨H, hA, hH⟩ := D.exists_comp E
  obtain ⟨H', hA', hH'⟩ := D'.exists_comp E
  have h1 : ComplexRep.IsIsomorphic H'.A.rep H.A.rep := by
    rw [hA, hA']
    refine (ComplexRep.isIsomorphic_prod_comm _ _).trans ?_
    refine ComplexRep.IsIsomorphic.trans ?_ (ComplexRep.isIsomorphic_prod_comm _ _)
    exact .trans ⟨D'.φ.toEquiv, D'.φ.map_smul⟩ (.symm ⟨D.φ.toEquiv, D.φ.map_smul⟩)
  refine AddMonoidHom.ext fun z ↦ (E.bijective_shift (K := K) (X := X)).1 ?_
  rw [← hH, ← hH', H.shift_eq_of_isIsomorphic H' h1]

end DegreeHomOver

/-- **The degree** `(V, n) ∈ R(G) × ℤ` of the representation `V ⊕ ℝⁿ`. -/
def GradedRepOver.degree (A : GradedRepOver 𝒜) : 𝒜.RepGroup × ℤ :=
  (AdmissibleReps.classOf A.mem, A.n)

theorem GradedRepOver.degree_add {A B C : GradedRepOver 𝒜} (φ : SumIsoOver A B C) :
    A.degree + B.degree = C.degree := by
  refine Prod.ext ?_ ?_
  · exact (AdmissibleReps.classOf_prod A.mem B.mem (AdmissibleReps.prod_mem A.mem B.mem)).symm.trans
      (AdmissibleReps.classOf_congr ⟨φ.toEquiv, φ.map_smul⟩ _ _)
  · exact (Nat.cast_add _ _).symm.trans (congrArg (Nat.cast : ℕ → ℤ) φ.n_eq)

namespace DegreePairOver

variable {P Q R : DegreePairOver 𝒜} {K X : PointedGSpace.{u} G}

/-- **The degree** `U - V ∈ R(G) × ℤ` of a pair `(U, V)`. -/
def degree (P : DegreePairOver 𝒜) : 𝒜.RepGroup × ℤ := P.1.degree - P.2.degree

/-- Each element of `R(G) × ℤ` is the degree of a pair. -/
theorem exists_degree_eq (a : 𝒜.RepGroup × ℤ) : ∃ P : DegreePairOver 𝒜, P.degree = a := by
  obtain ⟨U, V, hU, hV, h⟩ := AdmissibleReps.exists_eq_classOf_sub a.1
  exact ⟨(⟨⟨U, a.2.toNat⟩, hU⟩, ⟨⟨V, (-a.2).toNat⟩, hV⟩),
    Prod.ext h.symm (Int.toNat_sub_toNat_neg a.2)⟩

/-- Two pairs of the same degree have a common stabilization. -/
theorem exists_common (h : P.degree = Q.degree) :
    ∃ N : DegreePairOver 𝒜, Nonempty (DegreeHomOver P N) ∧ Nonempty (DegreeHomOver Q N) := by
  have h1 : P.1.degree + Q.2.degree = Q.1.degree + P.2.degree := sub_eq_sub_iff_add_eq_add.1 h
  have hn : (P.1.n : ℤ) + Q.2.n = Q.1.n + P.2.n := congrArg Prod.snd h1
  have h2 := congrArg Prod.fst h1
  change AdmissibleReps.classOf P.1.mem + AdmissibleReps.classOf Q.2.mem =
    AdmissibleReps.classOf Q.1.mem + AdmissibleReps.classOf P.2.mem at h2
  rw [← AdmissibleReps.classOf_prod _ _ (AdmissibleReps.prod_mem P.1.mem Q.2.mem),
    ← AdmissibleReps.classOf_prod _ _ (AdmissibleReps.prod_mem Q.1.mem P.2.mem)] at h2
  obtain ⟨W, hW, h3⟩ := (AdmissibleReps.classOf_eq_iff _ _).1 h2
  let B : GradedRepOver 𝒜 := ⟨⟨W, 0⟩, hW⟩
  let A := GradedRepOver.sum B Q.2
  let A' := GradedRepOver.sum B P.2
  have h4 := ComplexRepClass.mk_eq_mk_iff.2 h3
  simp only [ComplexRepClass.mk_prod] at h4
  have h5 : Nonempty (SumIsoOver A' Q.1 (GradedRepOver.sum A P.1)) := by
    refine SumIso.nonempty_iff.2 ⟨ComplexRepClass.mk_eq_mk_iff.1 ?_, ?_⟩
    · change ComplexRepClass.mk W + ComplexRepClass.mk P.2.rep + ComplexRepClass.mk Q.1.rep =
        ComplexRepClass.mk W + ComplexRepClass.mk Q.2.rep + ComplexRepClass.mk P.1.rep
      rw [add_assoc, add_comm (ComplexRepClass.mk P.2.rep), ← h4, add_assoc,
        add_comm (ComplexRepClass.mk P.1.rep)]
    · change 0 + P.2.n + Q.1.n = 0 + Q.2.n + P.1.n
      omega
  have h6 : Nonempty (SumIsoOver A' Q.2 (GradedRepOver.sum A P.2)) := by
    refine SumIso.nonempty_iff.2 ⟨ComplexRepClass.mk_eq_mk_iff.1 ?_, ?_⟩
    · exact add_right_comm (ComplexRepClass.mk W) (ComplexRepClass.mk P.2.rep)
        (ComplexRepClass.mk Q.2.rep)
    · exact Nat.add_right_comm 0 P.2.n Q.2.n
  obtain ⟨φ⟩ := h5
  obtain ⟨ψ⟩ := h6
  exact ⟨(GradedRepOver.sum A P.1, GradedRepOver.sum A P.2),
    ⟨⟨A, SumIso.toSum _ _, SumIso.toSum _ _⟩⟩, ⟨⟨A', φ, ψ⟩⟩⟩

/-! ### The canonical isomorphisms -/

variable (K X) in
/-- **The canonical isomorphism** of the groups of two pairs of the same degree. -/
def transition (h : P.degree = Q.degree) : P.Classes K X ≃+ Q.Classes K X :=
  let D := (exists_common h).choose_spec.1.some
  let D' := (exists_common h).choose_spec.2.some
  (AddEquiv.ofBijective _ (D.bijective_shift (K := K) (X := X))).trans
    (AddEquiv.ofBijective _ (D'.bijective_shift (K := K) (X := X))).symm

theorem _root_.TopComb.DegreeHomOver.degree_eq (D : DegreeHomOver P Q) : P.degree = Q.degree := by
  change P.1.degree - P.2.degree = Q.1.degree - Q.2.degree
  rw [← GradedRepOver.degree_add D.φ, ← GradedRepOver.degree_add D.ψ]
  abel

/-- **The canonical isomorphisms commute with all shift maps.** -/
theorem transition_spec (h : P.degree = Q.degree) (D : DegreeHomOver P R) (D' : DegreeHomOver Q R)
    (z : P.Classes K X) : D'.shift K X (transition K X h z) = D.shift K X z := by
  let N := (exists_common h).choose
  let E : DegreeHomOver P N := (exists_common h).choose_spec.1.some
  let E' : DegreeHomOver Q N := (exists_common h).choose_spec.2.some
  have h1 : E'.shift K X (transition K X h z) = E.shift K X z :=
    (AddEquiv.ofBijective _ (E'.bijective_shift (K := K) (X := X))).apply_symm_apply _
  obtain ⟨M, ⟨F⟩, ⟨F'⟩⟩ := exists_common (E.degree_eq.symm.trans D.degree_eq)
  obtain ⟨H, -, hH⟩ := E.exists_comp F
  obtain ⟨H', -, hH'⟩ := E'.exists_comp F
  obtain ⟨L, -, hL⟩ := D.exists_comp F'
  obtain ⟨L', -, hL'⟩ := D'.exists_comp F'
  refine (F'.bijective_shift (K := K) (X := X)).1 ?_
  rw [← hL', ← hL, L'.shift_eq H', L.shift_eq H, hH', hH, h1]

theorem eq_transition (h : P.degree = Q.degree) (D : DegreeHomOver P R) (D' : DegreeHomOver Q R)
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
  obtain ⟨H, -, hH⟩ := D.exists_comp E
  obtain ⟨H', -, hH'⟩ := D'.exists_comp E
  refine eq_transition _ H E' ?_
  rw [transition_spec h' H' E', hH', hH, transition_spec h D D']

/-- **The canonical isomorphisms are natural** in `K` and `X`. -/
theorem transition_map {K' X' : PointedGSpace.{u} G} (h : P.degree = Q.degree) (α : K' ⟶ K)
    (β : X ⟶ X') (z : P.Classes K X) :
    transition K' X' h (StableClassesOver.mapHom (repSmashMap K'.smul_pt K.smul_pt P.1.Space
        (map α))
      (repSmashMap X.smul_pt X'.smul_pt P.2.Space (map β)) z) =
        StableClassesOver.mapHom (repSmashMap K'.smul_pt K.smul_pt Q.1.Space (map α))
          (repSmashMap X.smul_pt X'.smul_pt Q.2.Space (map β)) (transition K X h z) := by
  obtain ⟨N, ⟨D⟩, ⟨D'⟩⟩ := exists_common h
  refine (eq_transition h D D' ?_).symm
  refine (StableClassesOver.shift_mapHom _ _ _ _ (map α) (map β) _).trans
    (Eq.trans ?_ (StableClassesOver.shift_mapHom _ _ _ _ (map α) (map β) _).symm)
  exact congrArg _ (transition_spec h D D' z)

/-! ### Suspensions of `X` -/

/-- An isomorphism of a real representation `E` with one of the representations `V ⊕ ℝⁿ`,
`V ∈ 𝒜`. -/
structure _root_.TopComb.MarkingOver (𝒜 : AdmissibleReps G) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DistribMulAction G E] extends Marking (G := G) E where
  mem : rep.rep ∈ 𝒜

/-- The pair `(V, n)` of a marking. -/
def _root_.TopComb.MarkingOver.gr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DistribMulAction G E] (m : MarkingOver 𝒜 E) : GradedRepOver 𝒜 := ⟨m.rep, m.mem⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DistribMulAction G E] (m : MarkingOver 𝒜 E)

variable (K X) in
/-- **The isomorphism** `ω₀ᴳ(S^U ∧ K; S^V ∧ S^E ∧ X) ≅ ω₀ᴳ(S^U ∧ K; S^N ∧ X)` of an isomorphism
`V ⊕ E ≅ N`. -/
def pushSum (U : GradedRepOver 𝒜) {V N : GradedRepOver 𝒜} (μ : SumIsoOver V m.gr N) :
    Classes K ((suspension E).obj X) (U, V) ≃+ Classes K X (U, N) :=
  StableClassesOver.homeoEquiv (.id G Smash.base) (sphereSumMap X.smul_pt (m.lin μ) (m.lin_smul μ))
    (.id G Smash.base) (sphereSumInv X.smul_pt (m.lin μ) (m.lin_smul μ)) (fun _ ↦ rfl)
      (fun _ ↦ rfl) (Homeomorph.symm_apply_apply _) (Homeomorph.apply_symm_apply _)

theorem pushSum_apply (U : GradedRepOver 𝒜) {V N : GradedRepOver 𝒜} (μ : SumIsoOver V m.gr N)
    (z : Classes K ((suspension E).obj X) (U, V)) : pushSum K X m U μ z =
      StableClassesOver.mapHom (.id G Smash.base)
        (sphereSumMap X.smul_pt (m.lin μ) (m.lin_smul μ)) z := rfl

/-- **The canonical isomorphisms are compatible with the isomorphisms** `V ⊕ E ≅ N`. -/
theorem pushSum_transition {U U' V V' N N' : GradedRepOver 𝒜} (μ : SumIsoOver V m.gr N)
    (μ' : SumIsoOver V' m.gr N') (h : degree (U, V) = degree (U', V'))
    (h' : degree (U, N) = degree (U', N')) (z : Classes K ((suspension E).obj X) (U, V)) :
    pushSum K X m U' μ' (transition K ((suspension E).obj X) h z) =
      transition K X h' (pushSum K X m U μ z) := by
  obtain ⟨⟨N₀, N₁⟩, ⟨D⟩, ⟨D'⟩⟩ := exists_common h
  let ν := SumIso.toSum N₁.1 m.rep
  obtain ⟨χ, hχ⟩ := SumIso.exists_middle D.ψ μ ν
  obtain ⟨χ', hχ'⟩ := SumIso.exists_middle D'.ψ μ' ν
  let F : DegreeHomOver (U, N) (N₀, GradedRepOver.sum N₁ m.gr) := ⟨D.A, D.φ, χ⟩
  let F' : DegreeHomOver (U', N') (N₀, GradedRepOver.sum N₁ m.gr) := ⟨D'.A, D'.φ, χ'⟩
  refine eq_transition h' F F' ?_
  have h1 := StableClassesOver.mapHom_sphereSumMap_shift (hk₀ := K.smul_pt) (hx₀ := X.smul_pt)
    D.φ.lin D.φ.lin_smul D.ψ.lin D.ψ.lin_smul (hμ := m.lin_smul μ) (hμ' := m.lin_smul ν)
    χ.lin χ.lin_smul (fun a v e ↦ hχ a v (m.iso e)) z
  have h2 := StableClassesOver.mapHom_sphereSumMap_shift (hk₀ := K.smul_pt) (hx₀ := X.smul_pt)
    D'.φ.lin D'.φ.lin_smul D'.ψ.lin D'.ψ.lin_smul (hμ := m.lin_smul μ') (hμ' := m.lin_smul ν)
    χ'.lin χ'.lin_smul (fun a v e ↦ hχ' a v (m.iso e)) (transition K _ h z)
  refine h2.symm.trans (Eq.trans (congrArg _ ?_) h1)
  exact transition_spec h D D' z

end DegreePairOver

end TopComb
