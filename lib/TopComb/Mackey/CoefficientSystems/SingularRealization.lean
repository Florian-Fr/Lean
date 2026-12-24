module

public import TopComb.Mackey.CoefficientSystems.SimplexPairs
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The realization of the singular simplices of a `G`-space

For a `G`-space `X` the space `SingularRealization X` is the quotient of the sum of the products
`{σ} × Δᵏ`, `σ : Δᵏ → X` a singular simplex, in which the faces are identified; no degeneracies are
used. It carries an action of `G`, and the evaluation `[σ, t] ↦ σ t` is a `G`-map to `X`.

A `SimplexFamily G X` is a `G`-stable family of singular simplices which is closed under faces; it
defines a closed subspace `F.realization`. For two families `W`, `V` the families
`W.filtration V k` consist of the simplices of `W` which have dimension `< k` or belong to `V`. The
characteristic map

`W_n × Δⁿ → |W.filtration V (n + 1)|`

is a relative homeomorphism of `(W_n, V_n) × (Δⁿ, ∂Δⁿ)` to
`(|W.filtration V (n + 1)|, |W.filtration V n|)`: `TopComb.ExcisiveMaps.characteristicMap`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology
open Convexity (StdSimplex)

namespace TopComb

universe u

section Carriers

variable {X : Type u} [TopologicalSpace X] {j k m : ℕ}

/-- The restriction of a singular simplex to a face. -/
def simplexRestrict (σ : C(StdSimplex ℝ (Fin (k + 1)), X)) (θ : Fin (j + 1) ↪o Fin (k + 1)) :
    C(StdSimplex ℝ (Fin (j + 1)), X) :=
  σ.comp ⟨StdSimplex.map θ, StdSimplex.continuous_map ℝ _⟩

theorem simplexRestrict_restrict (σ : C(StdSimplex ℝ (Fin (m + 1)), X))
    (θ : Fin (k + 1) ↪o Fin (m + 1)) (θ' : Fin (j + 1) ↪o Fin (k + 1)) :
    simplexRestrict (simplexRestrict σ θ) θ' = simplexRestrict σ (θ'.trans θ) :=
  ContinuousMap.ext fun _ => congrArg σ (StdSimplex.map_map _ _ _)

theorem simplexRestrict_refl (σ : C(StdSimplex ℝ (Fin (k + 1)), X)) :
    simplexRestrict σ (RelEmbedding.refl _) = σ :=
  ContinuousMap.ext fun t => congrArg σ (StdSimplex.map_id t)

/-- The point `t` of the simplex `σ` lies in the interior of the face `τ`, with coordinates `u`. -/
def IsCarrier (σ : C(StdSimplex ℝ (Fin (k + 1)), X)) (t : StdSimplex ℝ (Fin (k + 1)))
    (τ : C(StdSimplex ℝ (Fin (j + 1)), X)) (u : StdSimplex ℝ (Fin (j + 1))) : Prop :=
  u ∉ simplexBoundary j ∧ ∃ θ : Fin (j + 1) ↪o Fin (k + 1), u.map θ = t ∧ simplexRestrict σ θ = τ

/-- Every point of a simplex lies in the interior of a face. -/
theorem exists_interior_face (t : StdSimplex ℝ (Fin (k + 1))) :
    ∃ (j : ℕ) (θ : Fin (j + 1) ↪o Fin (k + 1)) (u : StdSimplex ℝ (Fin (j + 1))),
      u ∉ simplexBoundary j ∧ u.map θ = t := by
  classical
  let s : Finset (Fin (k + 1)) := {i | t.weights i ≠ 0}
  have hs : s.Nonempty := by
    by_contra h
    have h0 : ∀ i, t.weights i = 0 := fun i => by
      by_contra hi
      exact h ⟨i, by simp [s, hi]⟩
    have h1 := simplex_sum t
    simp [h0] at h1
  obtain ⟨j, hj⟩ : ∃ j, s.card = j + 1 := ⟨s.card - 1, (Nat.sub_add_cancel hs.card_pos).symm⟩
  let θ := s.orderEmbOfFin hj
  have hθ : ∀ i, i ∈ range θ ↔ t.weights i ≠ 0 := fun i => by
    rw [Finset.range_orderEmbOfFin]
    simp [s]
  obtain ⟨u, hu⟩ : t ∈ range (StdSimplex.map θ) := by
    rw [StdSimplex.mem_range_map_iff]
    intro i hi
    by_contra h
    exact hi ((hθ i).2 h)
  refine ⟨j, θ, u, fun h => ?_, hu⟩
  obtain ⟨i, hi⟩ := mem_simplexBoundary.1 h
  refine (hθ (θ i)).1 ⟨i, rfl⟩ ?_
  rw [← hu, weights_map_of_injective θ.injective, hi]

theorem orderEmbedding_eq_refl (θ : Fin (k + 1) ↪o Fin (k + 1)) : θ = RelEmbedding.refl _ :=
  OrderEmbedding.range_inj_of_wellFoundedLT.1
    ((Finite.surjective_of_injective θ.injective).range_eq.trans
      Function.surjective_id.range_eq.symm)

theorem exists_isCarrier (σ : C(StdSimplex ℝ (Fin (k + 1)), X)) (t) :
    ∃ (j : ℕ) (τ : C(StdSimplex ℝ (Fin (j + 1)), X)) (u : _), IsCarrier σ t τ u := by
  obtain ⟨j, θ, u, hu, h⟩ := exists_interior_face t
  exact ⟨j, _, u, hu, θ, h, rfl⟩

/-- The face which contains a point in its interior is unique. -/
theorem face_unique {t : StdSimplex ℝ (Fin (k + 1))} {θ : Fin (j + 1) ↪o Fin (k + 1)}
    {θ' : Fin (m + 1) ↪o Fin (k + 1)} {u : StdSimplex ℝ (Fin (j + 1))}
    {u' : StdSimplex ℝ (Fin (m + 1))} (hu : u ∉ simplexBoundary j) (hu' : u' ∉ simplexBoundary m)
    (h : u.map θ = t) (h' : u'.map θ' = t) : j = m ∧ HEq θ θ' ∧ HEq u u' := by
  have key : ∀ {j : ℕ} {θ : Fin (j + 1) ↪o Fin (k + 1)} {u : StdSimplex ℝ (Fin (j + 1))},
      u ∉ simplexBoundary j → u.map θ = t → range θ = {i | t.weights i ≠ 0} := by
    intro j θ u hu h
    ext i
    subst h
    change _ ↔ ¬ _ = _
    rw [weights_map_eq_zero_iff]
    constructor
    · rintro ⟨a, rfl⟩ h0
      exact hu (mem_simplexBoundary.2 ⟨a, h0 a rfl⟩)
    · intro h0
      push Not at h0
      obtain ⟨a, ha, -⟩ := h0
      exact ⟨a, ha⟩
  have hr : range θ = range θ' := (key hu h).trans (key hu' h').symm
  have hj : j = m := by
    have h1 := congrArg Nat.card (congrArg Set.Elem hr)
    rw [Nat.card_range_of_injective θ.injective, Nat.card_range_of_injective θ'.injective,
      Nat.card_fin, Nat.card_fin] at h1
    exact Nat.succ_injective h1
  subst hj
  obtain rfl : θ = θ' := OrderEmbedding.range_inj_of_wellFoundedLT.1 hr
  exact ⟨rfl, HEq.rfl, heq_of_eq (simplex_map_injective θ.injective (h.trans h'.symm))⟩

theorem IsCarrier.unique {σ : C(StdSimplex ℝ (Fin (k + 1)), X)} {t}
    {τ : C(StdSimplex ℝ (Fin (j + 1)), X)} {u} {τ' : C(StdSimplex ℝ (Fin (m + 1)), X)} {u'}
    (h : IsCarrier σ t τ u) (h' : IsCarrier σ t τ' u') : j = m ∧ HEq τ τ' ∧ HEq u u' := by
  obtain ⟨hu, θ, h1, h2⟩ := h
  obtain ⟨hu', θ', h1', h2'⟩ := h'
  obtain ⟨rfl, h3, h4⟩ := face_unique hu hu' h1 h1'
  obtain rfl := eq_of_heq h3
  exact ⟨rfl, heq_of_eq (h2.symm.trans h2'), h4⟩

variable (X) in
/-- The equivalence relation of the realization: two points of simplices are identified if they
have the same coordinates in the same face. -/
def simplexSetoid :
    Setoid (Σ k, C(StdSimplex ℝ (Fin (k + 1)), X) × StdSimplex ℝ (Fin (k + 1))) where
  r p q := ∃ (j : ℕ) (τ : C(StdSimplex ℝ (Fin (j + 1)), X)) (u : _),
    IsCarrier p.2.1 p.2.2 τ u ∧ IsCarrier q.2.1 q.2.2 τ u
  iseqv :=
    { refl := fun p => by
        obtain ⟨j, τ, u, h⟩ := exists_isCarrier p.2.1 p.2.2
        exact ⟨j, τ, u, h, h⟩
      symm := fun ⟨j, τ, u, h, h'⟩ => ⟨j, τ, u, h', h⟩
      trans := by
        rintro _ _ _ ⟨j, τ, u, h1, h2⟩ ⟨j', τ', u', h3, h4⟩
        obtain ⟨rfl, h, h'⟩ := h2.unique h3
        obtain rfl := eq_of_heq h
        obtain rfl := eq_of_heq h'
        exact ⟨j, τ, u, h1, h4⟩ }

end Carriers

/-- **The realization of the singular simplices of a space**, with identification of the faces. -/
def SingularRealization (X : Type u) [TopologicalSpace X] : Type u :=
  Quotient (simplexSetoid X)

namespace SingularRealization

variable {X : Type u} [TopologicalSpace X] {j k m : ℕ}

/-- The point of the realization with coordinates `t` in the simplex `σ`. -/
def mk (σ : C(StdSimplex ℝ (Fin (k + 1)), X)) (t : StdSimplex ℝ (Fin (k + 1))) :
    SingularRealization X :=
  Quotient.mk (simplexSetoid X) ⟨k, σ, t⟩

theorem ind {p : SingularRealization X → Prop}
    (h : ∀ (k : ℕ) (σ : C(StdSimplex ℝ (Fin (k + 1)), X)) t, p (mk σ t)) (x) : p x :=
  Quotient.ind (fun q => h q.1 q.2.1 q.2.2) x

theorem mk_eq_iff {σ : C(StdSimplex ℝ (Fin (k + 1)), X)} {t}
    {σ' : C(StdSimplex ℝ (Fin (m + 1)), X)} {t'} : mk σ t = mk σ' t' ↔
      ∃ (j : ℕ) (τ : C(StdSimplex ℝ (Fin (j + 1)), X)) (u : _),
        IsCarrier σ t τ u ∧ IsCarrier σ' t' τ u :=
  Quotient.eq (r := simplexSetoid X)

/-- The identification of the faces. -/
theorem mk_map (σ : C(StdSimplex ℝ (Fin (k + 1)), X)) (θ : Fin (j + 1) ↪o Fin (k + 1)) (t) :
    mk σ (t.map θ) = mk (simplexRestrict σ θ) t := by
  obtain ⟨i, τ, u, hu, θ', h1, h2⟩ := exists_isCarrier (simplexRestrict σ θ) t
  refine mk_eq_iff.2 ⟨i, τ, u, ⟨hu, θ'.trans θ, ?_, ?_⟩, hu, θ', h1, h2⟩
  · rw [← h1]
    exact (StdSimplex.map_map (R := ℝ) u θ' θ).symm
  · rw [← h2, simplexRestrict_restrict]

instance instTopologicalSpace : TopologicalSpace (SingularRealization X) :=
  ⨆ p : Σ k, C(StdSimplex ℝ (Fin (k + 1)), X),
    TopologicalSpace.coinduced (mk p.2)
      (inferInstanceAs (TopologicalSpace (StdSimplex ℝ (Fin (p.1 + 1)))))

/-- A subset of the realization is closed if its intersections with all simplices are closed. -/
theorem isClosed_iff {V : Set (SingularRealization X)} :
    IsClosed V ↔ ∀ (k : ℕ) (σ : C(StdSimplex ℝ (Fin (k + 1)), X)),
      IsClosed {t : StdSimplex ℝ (Fin (k + 1)) | mk σ t ∈ V} := by
  rw [isClosed_iSup_iff]
  exact ⟨fun h k σ => isClosed_coinduced.1 (h ⟨k, σ⟩), fun h p => isClosed_coinduced.2 (h p.1 p.2)⟩

theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : SingularRealization X → Y} :
    Continuous f ↔ ∀ (k : ℕ) (σ : C(StdSimplex ℝ (Fin (k + 1)), X)),
      Continuous fun t => f (mk σ t) := by
  simp only [_root_.continuous_iff_isClosed (f := f), isClosed_iff]
  exact ⟨fun h k σ => continuous_iff_isClosed.2 fun V hV => h V hV k σ,
    fun h V hV k σ => hV.preimage (h k σ)⟩

theorem continuous_mk (σ : C(StdSimplex ℝ (Fin (k + 1)), X)) : Continuous (mk σ) :=
  continuous_iff.1 continuous_id k σ

/-- Maps out of the realization. -/
def lift {Y : Type*} (f : ∀ k, C(StdSimplex ℝ (Fin (k + 1)), X) → StdSimplex ℝ (Fin (k + 1)) → Y)
    (hf : ∀ {j k} (σ : C(StdSimplex ℝ (Fin (k + 1)), X)) (θ : Fin (j + 1) ↪o Fin (k + 1)) t,
      f k σ (t.map θ) = f j (simplexRestrict σ θ) t) : SingularRealization X → Y :=
  Quotient.lift (fun p => f p.1 p.2.1 p.2.2) fun p q => by
    rintro ⟨j, τ, u, ⟨-, θ, h1, h2⟩, -, θ', h1', h2'⟩
    rw [← h1, ← h1', hf, hf, h2, h2']

/-- The evaluation `[σ, t] ↦ σ t`. -/
def eval : C(SingularRealization X, X) where
  toFun := lift (fun _ σ t => σ t) fun _ _ _ => rfl
  continuous_toFun := continuous_iff.2 fun _ σ => σ.continuous

@[simp]
theorem eval_mk (σ : C(StdSimplex ℝ (Fin (k + 1)), X)) (t) : eval (mk σ t) = σ t := rfl

/-- The map of realizations induced by a continuous map. -/
def map {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) :
    C(SingularRealization X, SingularRealization Y) where
  toFun := lift (fun _ σ t => mk (f.comp σ) t) fun σ θ t => mk_map (f.comp σ) θ t
  continuous_toFun := continuous_iff.2 fun _ σ => continuous_mk (f.comp σ)

@[simp]
theorem map_mk {Y : Type u} [TopologicalSpace Y] (f : C(X, Y))
    (σ : C(StdSimplex ℝ (Fin (k + 1)), X)) (t) : map f (mk σ t) = mk (f.comp σ) t := rfl

variable {G : Type u} [Group G] [MulAction G X] [ContinuousConstSMul G X]

instance : MulAction G (SingularRealization X) where
  smul g := lift (fun _ σ t => mk (g • σ) t) fun σ θ t => mk_map (g • σ) θ t
  one_smul := ind fun _ σ t => congrArg (mk · t) (one_smul G σ)
  mul_smul g h := ind fun _ σ t => congrArg (mk · t) (mul_smul g h σ)

theorem smul_mk (g : G) (σ : C(StdSimplex ℝ (Fin (k + 1)), X)) (t) :
    g • mk σ t = mk (g • σ) t := rfl

instance : ContinuousConstSMul G (SingularRealization X) :=
  ⟨fun g => continuous_iff.2 fun _ σ => continuous_mk (g • σ)⟩

theorem eval_smul (g : G) (x : SingularRealization X) : eval (g • x) = g • eval x :=
  ind (p := fun x => eval (g • x) = g • eval x) (fun _ _ _ => rfl) x

end SingularRealization

/-! ### Families of simplices -/

variable (G : Type u) [Group G] (X : Type u) [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- **A family of singular simplices** of a `G`-space, stable under `G` and under faces. -/
structure SimplexFamily where of ::
  /-- The simplices of dimension `n`. -/
  simplices : ∀ n, Set C(StdSimplex ℝ (Fin (n + 1)), X)
  smul_mem : ∀ {n} (g : G) {σ}, σ ∈ simplices n → g • σ ∈ simplices n
  restrict_mem : ∀ {j k} (θ : Fin (j + 1) ↪o Fin (k + 1)) {σ}, σ ∈ simplices k →
    simplexRestrict σ θ ∈ simplices j

variable {G X}

namespace SimplexFamily

open SingularRealization

variable (W V : SimplexFamily G X) {j k n : ℕ}

/-- **The realization of a family of simplices.** -/
def realization : SubMulAction G (SingularRealization X) where
  carrier := {p | ∃ (j : ℕ) (τ : C(StdSimplex ℝ (Fin (j + 1)), X)) (u : _),
    τ ∈ W.simplices j ∧ mk τ u = p}
  smul_mem' g := by
    rintro _ ⟨j, τ, u, h, rfl⟩
    exact ⟨j, g • τ, u, W.smul_mem g h, rfl⟩

variable {W V}

theorem mk_mem {σ : C(StdSimplex ℝ (Fin (k + 1)), X)} (h : σ ∈ W.simplices k) (t) :
    mk σ t ∈ W.realization :=
  ⟨k, σ, t, h, rfl⟩

theorem mk_mem_iff_of_interior {σ : C(StdSimplex ℝ (Fin (k + 1)), X)} {t}
    (ht : t ∉ simplexBoundary k) : mk σ t ∈ W.realization ↔ σ ∈ W.simplices k := by
  refine ⟨?_, fun h => mk_mem h t⟩
  rintro ⟨m, ρ, v, hρ, h⟩
  obtain ⟨j, τ, u, ⟨hu, θ, -, rfl⟩, h2⟩ := mk_eq_iff.1 h
  have h3 : IsCarrier σ t σ t :=
    ⟨ht, RelEmbedding.refl _, StdSimplex.map_id t, simplexRestrict_refl σ⟩
  obtain ⟨rfl, h4, -⟩ := h2.unique h3
  exact eq_of_heq h4 ▸ W.restrict_mem θ hρ

theorem mk_mem_iff {σ : C(StdSimplex ℝ (Fin (k + 1)), X)} {t} : mk σ t ∈ W.realization ↔
    ∃ (j : ℕ) (θ : Fin (j + 1) ↪o Fin (k + 1)) (u : StdSimplex ℝ (Fin (j + 1))),
      simplexRestrict σ θ ∈ W.simplices j ∧ u.map θ = t := by
  constructor
  · intro h
    obtain ⟨j, θ, u, hu, rfl⟩ := exists_interior_face t
    rw [mk_map, mk_mem_iff_of_interior hu] at h
    exact ⟨j, θ, u, h, rfl⟩
  · rintro ⟨j, θ, u, h, rfl⟩
    rw [mk_map]
    exact mk_mem h u

theorem realization_mono (h : ∀ n, W.simplices n ⊆ V.simplices n) :
    W.realization ≤ V.realization := by
  rintro _ ⟨j, τ, u, hτ, rfl⟩
  exact mk_mem (h j hτ) u

/-- Unions of images of closed sets in the faces of a simplex are closed. -/
theorem isClosed_faces (p : ∀ j, (Fin (j + 1) ↪o Fin (k + 1)) → Prop)
    (V : ∀ j, (Fin (j + 1) ↪o Fin (k + 1)) → Set (StdSimplex ℝ (Fin (j + 1))))
    (hV : ∀ j θ, p j θ → IsClosed (V j θ)) :
    IsClosed {t : StdSimplex ℝ (Fin (k + 1)) | ∃ j θ, p j θ ∧ ∃ u ∈ V j θ, u.map θ = t} := by
  have h : {t : StdSimplex ℝ (Fin (k + 1)) | ∃ j θ, p j θ ∧ ∃ u ∈ V j θ, u.map θ = t} =
      ⋃ i : Fin (k + 1), ⋃ θ : {θ : Fin (i + 1) ↪o Fin (k + 1) // p i θ},
        StdSimplex.map θ.1 '' V i θ.1 := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨j, θ, hp, u, hu, h⟩
      have hj : j < k + 1 := by
        have := Fintype.card_le_of_embedding θ.toEmbedding
        simp only [Fintype.card_fin] at this
        lia
      exact ⟨⟨j, hj⟩, θ, hp, u, hu, h⟩
    · rintro ⟨i, θ, hp, u, hu, h⟩
      exact ⟨i, θ, hp, u, hu, h⟩
  have : T2Space (StdSimplex ℝ (Fin (k + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights (R := ℝ) (M := Fin (k + 1))).t2Space
  rw [h]
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun θ =>
    ((hV i θ.1 θ.2).isCompact.image (StdSimplex.continuous_map ℝ _)).isClosed

theorem isClosed_realization : IsClosed (W.realization : Set (SingularRealization X)) := by
  refine isClosed_iff.2 fun k σ => ?_
  convert isClosed_faces (fun j θ => simplexRestrict σ θ ∈ W.simplices j) (fun _ _ => univ)
    fun _ _ _ => isClosed_univ using 1
  ext t
  refine mk_mem_iff.trans ?_
  simp

variable (W V)

/-- **The filtration by dimension**: the simplices of `W` which have dimension `< k` or belong
to `V`. -/
def filtration (k : ℕ) : SimplexFamily G X where
  simplices j := {σ ∈ W.simplices j | j < k ∨ σ ∈ V.simplices j}
  smul_mem g _ h := ⟨W.smul_mem g h.1, h.2.imp_right (V.smul_mem g)⟩
  restrict_mem {j m} θ _ h := ⟨W.restrict_mem θ h.1, h.2.imp (fun hm => by
    have := Fintype.card_le_of_embedding θ.toEmbedding
    simp only [Fintype.card_fin] at this
    lia) (V.restrict_mem θ)⟩

theorem filtration_mono {k m : ℕ} (h : k ≤ m) :
    (W.filtration V k).realization ≤ (W.filtration V m).realization :=
  realization_mono fun _ _ hσ => ⟨hσ.1, hσ.2.imp_left fun h' => h'.trans_le h⟩

variable {W V} in
theorem mem_filtration {σ : C(StdSimplex ℝ (Fin (j + 1)), X)} (h : σ ∈ W.simplices j)
    (h' : j < k ∨ σ ∈ V.simplices j) : σ ∈ (W.filtration V k).simplices j :=
  ⟨h, h'⟩

/-- The pair `(W_n, V_n)` of discrete `G`-spaces. -/
def simplexSet (n : ℕ) : GSpacePair G :=
  letI : TopologicalSpace {σ // σ ∈ W.simplices n} := ⊥
  letI : MulAction G {σ // σ ∈ W.simplices n} :=
    { smul := fun g σ => ⟨g • σ.1, W.smul_mem g σ.2⟩
      one_smul := fun σ => Subtype.ext (one_smul G σ.1)
      mul_smul := fun g h σ => Subtype.ext (mul_smul g h σ.1) }
  haveI : ContinuousConstSMul G {σ // σ ∈ W.simplices n} := ⟨fun _ => continuous_bot⟩
  { carrier := {σ // σ ∈ W.simplices n}
    sub := {σ | σ.1 ∈ V.simplices n}
    smul_mem := fun g _ h => V.smul_mem g h }

instance (n : ℕ) : DiscreteTopology (W.simplexSet V n).carrier := ⟨rfl⟩

end SimplexFamily

namespace GSpacePair

variable {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]

/-- The pair `(B, A ∩ B)` of invariant subspaces of a `G`-space. -/
abbrev subPair (B A : SubMulAction G Z) : GSpacePair G :=
  ofSets (B : Set Z) A (fun g _ h => B.smul_mem g h) fun g _ h => A.smul_mem g h

end GSpacePair

namespace SimplexFamily

open SingularRealization GSpacePair

variable (W V : SimplexFamily G X)

/-- **The characteristic map** `(W_n, V_n) × (Δⁿ, ∂Δⁿ) → (|F_{n+1}|, |F_n|)`, where `F` is the
filtration by dimension. -/
def characteristicMap (n : ℕ) : simplexPair (W.simplexSet V n) (simplexBoundary n) ⟶
    subPair (W.filtration V (n + 1)).realization (W.filtration V n).realization :=
  ⟨⟨fun x => ⟨mk x.1.1 x.2, mk_mem (mem_filtration x.1.2 (.inl n.lt_succ_self)) x.2⟩, by
      refine Continuous.subtype_mk ?_ _
      exact continuous_prod_of_discrete_left.2 fun σ => continuous_mk σ.1⟩,
    fun _ _ => rfl, fun {x} hx => by
      rcases hx with h | h
      · exact mk_mem (mem_filtration x.1.2 (.inr h)) x.2
      · obtain ⟨j, θ, u, hu, h1⟩ := exists_interior_face x.2
        refine mk_mem_iff.2 ⟨j, θ, u, mem_filtration (W.restrict_mem θ x.1.2) (.inl ?_), h1⟩
        have h2 := Fintype.card_le_of_embedding θ.toEmbedding
        simp only [Fintype.card_fin] at h2
        refine lt_of_le_of_ne (by lia) ?_
        rintro rfl
        obtain rfl : θ = RelEmbedding.refl _ := orderEmbedding_eq_refl θ
        exact hu ((StdSimplex.map_id u).symm.trans h1 ▸ h)⟩

theorem _root_.TopComb.ExcisiveMaps.characteristicMap
    {𝓦 : ∀ ⦃P Q : GSpacePair G⦄, (P ⟶ Q) → Prop} (h𝓦 : ExcisiveMaps 𝓦) (n : ℕ) :
    𝓦 (W.characteristicMap V n) := by
  have hmem {σ : (W.simplexSet V n).carrier} {t} (h : t ∉ simplexBoundary n)
      (h' : mk σ.1 t ∈ (W.filtration V n).realization) : σ.1 ∈ V.simplices n :=
    ((mk_mem_iff_of_interior h).1 h').2.resolve_left (lt_irrefl n)
  refine h𝓦.of_simplexPair _ _ (isClosed_realization.preimage continuous_subtype_val)
    (fun A h1 h2 => ?_) (fun σ t h => ?_) (fun σ t σ' t' hσ ht h => ?_) fun y hy => ?_
  · have hc := isClosed_realization (W := W.filtration V (n + 1))
    have h1' := hc.isClosedMap_subtype_val _ h1
    refine (hc.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).2 ?_
    refine isClosed_iff.2 fun k σ => ?_
    have h3 : mk σ ⁻¹' (Subtype.val '' A) = mk σ ⁻¹' (Subtype.val '' (A ∩
        (subPair (W.filtration V (n + 1)).realization (W.filtration V n).realization).sub)) ∪
        {t | ∃ j θ, (j = n ∧ simplexRestrict σ θ ∈ W.simplices j) ∧
          ∃ u ∈ mk (simplexRestrict σ θ) ⁻¹' (Subtype.val '' A), u.map θ = t} := by
      ext t
      constructor
      · rintro ⟨y, hy, hyt⟩
        by_cases hs : y.1 ∈ (W.filtration V n).realization
        · exact .inl ⟨y, ⟨hy, hs⟩, hyt⟩
        · obtain ⟨j, θ, u, hu, rfl⟩ := exists_interior_face t
          have h4 : y.1 = mk (simplexRestrict σ θ) u := hyt.trans (mk_map σ θ u)
          have h5 := y.2
          rw [SetLike.mem_coe, h4, mk_mem_iff_of_interior hu] at h5
          rw [h4, mk_mem_iff_of_interior hu] at hs
          refine .inr ⟨j, θ, ⟨?_, h5.1⟩, u, ⟨y, hy, h4⟩, rfl⟩
          by_contra hj
          exact hs ⟨h5.1, h5.2.imp_left fun h => by lia⟩
      · rintro (⟨y, hy, hyt⟩ | ⟨j, θ, -, u, hu, rfl⟩)
        · exact ⟨y, hy.1, hyt⟩
        · rw [mem_preimage, mk_map]
          exact hu
    refine (congrArg IsClosed h3).mpr ((h1'.preimage (continuous_mk σ)).union
      (isClosed_faces _ _ ?_))
    rintro j θ ⟨rfl, hθ⟩
    have h4 : mk (simplexRestrict σ θ) ⁻¹' (Subtype.val '' A) = (fun u =>
        (((⟨_, hθ⟩ : (W.simplexSet V j).carrier), u) : TrivialProd _ _)) ⁻¹'
          ((W.characteristicMap V j).toMap ⁻¹' A) := by
      ext u
      constructor
      · rintro ⟨y, hy, h⟩
        have h' : y = (W.characteristicMap V j).toMap (⟨_, hθ⟩, u) := Subtype.ext h
        change (W.characteristicMap V j).toMap (⟨_, hθ⟩, u) ∈ A
        exact h' ▸ hy
      · intro h
        exact ⟨_, h, rfl⟩
    rw [h4]
    exact h2.preimage (TrivialProd.continuous_mk continuous_const continuous_id)
  · by_cases ht : t ∈ simplexBoundary n
    · exact .inr ht
    · exact .inl (hmem ht h)
  · obtain ⟨j, τ, u, h1, h2⟩ := mk_eq_iff.1 (congrArg Subtype.val h)
    have h3 : IsCarrier σ.1 t σ.1 t :=
      ⟨ht, RelEmbedding.refl _, StdSimplex.map_id t, simplexRestrict_refl σ.1⟩
    obtain ⟨rfl, h4, h5⟩ := h3.unique h1
    obtain rfl := eq_of_heq h4
    obtain rfl := eq_of_heq h5
    obtain ⟨-, θ, h6, h7⟩ := h2
    obtain rfl : θ = RelEmbedding.refl _ := orderEmbedding_eq_refl θ
    exact ⟨Subtype.ext (h7.symm.trans (simplexRestrict_refl _)),
      (StdSimplex.map_id t).symm.trans h6⟩
  · obtain ⟨y, j, τ, u, hτ, rfl⟩ := y
    obtain ⟨m, θ, v, hv, rfl⟩ := exists_interior_face u
    have h4 : mk (simplexRestrict τ θ) v ∉ (W.filtration V n).realization :=
      fun h => hy (by
        change mk τ (v.map θ) ∈ (W.filtration V n).realization
        rwa [mk_map])
    rw [mk_mem_iff_of_interior hv] at h4
    have h5 := (W.filtration V (n + 1)).restrict_mem θ hτ
    obtain rfl : m = n := by
      by_contra hj
      exact h4 ⟨h5.1, h5.2.imp_left fun h => by lia⟩
    exact ⟨⟨_, h5.1⟩, v, Subtype.ext (mk_map τ θ v).symm⟩

end SimplexFamily

end TopComb
