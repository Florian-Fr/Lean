module

public import TopComb.Simplicial.EdgePathCocycle
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Group

/-!
# A presentation of the edge-path group from a spanning tree

For an abstract simplicial complex `K` on a linearly ordered vertex type and a vertex `v₀`, the
edge-path group `K.EdgePathGroup v₀` has the presentation

* generators: the edges `ab`, `a < b`, of the component of `v₀` that are not in a spanning tree
  (`EdgeGen K v₀`);
* relators: `x_ab · x_bc · x_ac⁻¹` for the triangles `a < b < c` of the component of `v₀`, where
  the letters of tree edges are omitted (`edgeRels K v₀`).

This is the presentation of the CW quotient `|K| / T` by a spanning tree `T` (Hatcher, Prop. 0.17
and §1.2), here obtained combinatorially: the tree is a breadth-first tree (`bfsParent`), its paths
form a path system (`bfsPathSystem`), and the cocycle of the generators inverts the map sending a
generator to its loop (`edgePresentationEquiv`). The declarations are in the namespace `TopComb`.

From the formalization of arXiv:2109.11952 (Lemma 3.3 there).
-/

@[expose] public section

universe u

namespace TopComb

open AbstractSimplicialComplex

variable {ι : Type u} {K : AbstractSimplicialComplex ι}

/-! ### Lengths and distances -/

/-- The number of edges of an edge path. -/
def edgePathLength : ∀ {a b : ι}, K.EdgePath a b → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => edgePathLength p + 1

@[simp]
theorem edgePathLength_nil {a : ι} : edgePathLength (EdgePath.nil : K.EdgePath a a) = 0 := rfl

@[simp]
theorem edgePathLength_cons {a b c : ι} (h : K.IsEdge a b) (p : K.EdgePath b c) :
    edgePathLength (EdgePath.cons h p) = edgePathLength p + 1 := rfl

@[simp]
theorem edgePathLength_append {a b c : ι} (p : K.EdgePath a b) (q : K.EdgePath b c) :
    edgePathLength (p.append q) = edgePathLength p + edgePathLength q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]; omega

@[simp]
theorem edgePathLength_reverse {a b : ι} (p : K.EdgePath a b) :
    edgePathLength p.reverse = edgePathLength p := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]

theorem eq_of_edgePathLength_eq_zero {a b : ι} (p : K.EdgePath a b) (hp : edgePathLength p = 0) :
    a = b := by
  cases p with
  | nil => rfl
  | cons h p => simp at hp

/-- An edge path between distinct vertices ends with an edge. -/
theorem edgePath_exists_last {a b : ι} (p : K.EdgePath a b) (hne : a ≠ b) :
    ∃ c, ∃ q : K.EdgePath a c, K.IsEdge c b ∧ edgePathLength q + 1 = edgePathLength p := by
  have hl := edgePathLength_reverse p
  generalize p.reverse = r at hl
  cases r with
  | nil => exact absurd rfl hne
  | cons h q => exact ⟨_, q.reverse, h.symm, by simpa using hl⟩

variable (K) in
/-- The length of a shortest edge path from `v₀` to `a` (`0` if there is none). -/
noncomputable def edgeDist (v₀ a : ι) : ℕ := sInf {n | ∃ p : K.EdgePath v₀ a, edgePathLength p = n}

theorem edgeDist_le {v₀ a : ι} (p : K.EdgePath v₀ a) : edgeDist K v₀ a ≤ edgePathLength p :=
  Nat.sInf_le ⟨p, rfl⟩

theorem exists_edgePathLength_eq_edgeDist {v₀ a : ι} (ha : EdgeReachable K v₀ a) :
    ∃ p : K.EdgePath v₀ a, edgePathLength p = edgeDist K v₀ a :=
  Nat.sInf_mem (s := {n | ∃ p : K.EdgePath v₀ a, edgePathLength p = n})
    (ha.elim fun p => ⟨edgePathLength p, p, rfl⟩)

theorem edgeDist_self (v₀ : ι) : edgeDist K v₀ v₀ = 0 :=
  Nat.le_zero.mp (edgeDist_le (.nil : K.EdgePath v₀ v₀))

theorem eq_of_edgeDist_eq_zero {v₀ a : ι} (ha : EdgeReachable K v₀ a)
    (h : edgeDist K v₀ a = 0) : v₀ = a := by
  obtain ⟨p, hp⟩ := exists_edgePathLength_eq_edgeDist ha
  exact eq_of_edgePathLength_eq_zero p (hp.trans h)

theorem edgeDist_le_edgeDist_add_one {v₀ a b : ι} (ha : EdgeReachable K v₀ a) (h : K.IsEdge a b) :
    edgeDist K v₀ b ≤ edgeDist K v₀ a + 1 := by
  obtain ⟨p, hp⟩ := exists_edgePathLength_eq_edgeDist ha
  have := edgeDist_le (p.append (.cons h .nil))
  simp only [edgePathLength_append, edgePathLength_cons, edgePathLength_nil] at this
  omega

theorem exists_bfsParent {v₀ a : ι} (ha : EdgeReachable K v₀ a) (hne : a ≠ v₀) :
    ∃ b, EdgeReachable K v₀ b ∧ K.IsEdge b a ∧ edgeDist K v₀ b + 1 = edgeDist K v₀ a := by
  obtain ⟨p, hp⟩ := exists_edgePathLength_eq_edgeDist ha
  obtain ⟨c, q, hc, hq⟩ := edgePath_exists_last p (Ne.symm hne)
  have h1 := edgeDist_le q
  have h2 := edgeDist_le_edgeDist_add_one ⟨q⟩ hc
  exact ⟨c, ⟨q⟩, hc, by omega⟩

open Classical in
variable (K) in
/-- The parent of a vertex `a ≠ v₀` of the component of `v₀` in a breadth-first spanning tree: a
neighbour one step closer to `v₀`. -/
noncomputable def bfsParent (v₀ a : ι) : ι :=
  if h : EdgeReachable K v₀ a ∧ a ≠ v₀ then (exists_bfsParent h.1 h.2).choose else a

theorem bfsParent_spec {v₀ a : ι} (ha : EdgeReachable K v₀ a) (hne : a ≠ v₀) :
    EdgeReachable K v₀ (bfsParent K v₀ a) ∧ K.IsEdge (bfsParent K v₀ a) a ∧
      edgeDist K v₀ (bfsParent K v₀ a) + 1 = edgeDist K v₀ a := by
  unfold bfsParent
  split_ifs with h
  · exact (exists_bfsParent h.1 h.2).choose_spec
  · exact absurd ⟨ha, hne⟩ h

theorem bfsParent_ne {v₀ a : ι} (ha : EdgeReachable K v₀ a) (hne : a ≠ v₀) :
    bfsParent K v₀ a ≠ a := by
  intro e
  have := (bfsParent_spec ha hne).2.2
  rw [e] at this
  omega

/-! ### The tree path system -/

/-- The path from `v₀` to `a` in the breadth-first tree, by recursion on `n = edgeDist K v₀ a`. -/
noncomputable def bfsPathAux (v₀ : ι) :
    ∀ (n : ℕ) (a : ι), EdgeReachable K v₀ a → edgeDist K v₀ a = n → K.EdgePath v₀ a
  | 0, _, ha, hn => eq_of_edgeDist_eq_zero ha hn ▸ .nil
  | n + 1, a, ha, hn =>
    have hne : a ≠ v₀ := fun e => by rw [e, edgeDist_self] at hn; omega
    (bfsPathAux v₀ n (bfsParent K v₀ a) (bfsParent_spec ha hne).1 (by
      have := (bfsParent_spec ha hne).2.2; omega)).append (.cons (bfsParent_spec ha hne).2.1 .nil)

theorem bfsPathAux_base {v₀ : ι} (n : ℕ) (ha : EdgeReachable K v₀ v₀) (hn : edgeDist K v₀ v₀ = n) :
    bfsPathAux v₀ n v₀ ha hn = .nil := by
  cases n with
  | zero => rfl
  | succ n => rw [edgeDist_self] at hn; omega

theorem bfsPathAux_eq {v₀ a : ι} (ha : EdgeReachable K v₀ a) (hne : a ≠ v₀) (n : ℕ)
    (hn : edgeDist K v₀ a = n) :
    bfsPathAux v₀ n a ha hn = (bfsPathAux v₀ (edgeDist K v₀ (bfsParent K v₀ a))
      (bfsParent K v₀ a) (bfsParent_spec ha hne).1 rfl).append
        (.cons (bfsParent_spec ha hne).2.1 .nil) := by
  have h := (bfsParent_spec ha hne).2.2
  cases n with
  | zero => exact absurd (eq_of_edgeDist_eq_zero ha hn).symm hne
  | succ n =>
    obtain rfl : n = edgeDist K v₀ (bfsParent K v₀ a) := by omega
    rw [bfsPathAux]

variable (K) in
/-- The path system of the breadth-first tree. -/
noncomputable def bfsPathSystem (v₀ : ι) : EdgePathSystem K v₀ where
  path a ha := bfsPathAux v₀ _ a ha rfl
  path_base := bfsPathAux_base _ _ _

theorem bfsPathSystem_path {v₀ a : ι} (ha : EdgeReachable K v₀ a) (hne : a ≠ v₀) :
    (bfsPathSystem K v₀).path a ha = ((bfsPathSystem K v₀).path (bfsParent K v₀ a)
      (bfsParent_spec ha hne).1).append (.cons (bfsParent_spec ha hne).2.1 .nil) :=
  bfsPathAux_eq ha hne _ rfl

variable (K) in
/-- `ab` is an edge of the breadth-first tree of the component of `v₀`. -/
def IsBfsTreeEdge (v₀ a b : ι) : Prop :=
  (EdgeReachable K v₀ b ∧ b ≠ v₀ ∧ bfsParent K v₀ b = a) ∨
    (EdgeReachable K v₀ a ∧ a ≠ v₀ ∧ bfsParent K v₀ a = b)

theorem IsBfsTreeEdge.symm {v₀ a b : ι} (h : IsBfsTreeEdge K v₀ a b) : IsBfsTreeEdge K v₀ b a :=
  Or.symm h

/-- The loop of a tree edge is trivial. -/
theorem elem_bfsPathSystem_of_isBfsTreeEdge {v₀ a b : ι} (ha : EdgeReachable K v₀ a)
    (h : K.IsEdge a b) (ht : IsBfsTreeEdge K v₀ a b) : (bfsPathSystem K v₀).elem ha h = 1 := by
  have key : ∀ {b : ι} (hb : EdgeReachable K v₀ b) (hne : b ≠ v₀)
      (ha : EdgeReachable K v₀ (bfsParent K v₀ b)) (h : K.IsEdge (bfsParent K v₀ b) b),
      (bfsPathSystem K v₀).elem ha h = 1 := fun hb hne _ _ =>
    (bfsPathSystem K v₀).elem_eq_one _ _ (bfsPathSystem_path hb hne)
  rcases ht with ⟨hb, hne, rfl⟩ | ⟨-, hne, rfl⟩
  · exact key hb hne ha h
  · have hb := ha.of_isEdge h
    have e := (bfsPathSystem K v₀).elem_symm hb h.symm
    rw [key ha hne hb h.symm, inv_one] at e
    exact e

/-- The product of a cocycle along a tree path is trivial if the cocycle is trivial on tree
edges. -/
theorem edgeCocycleProd_bfsPath {G : Type*} [Group G] (w : ι → ι → G) {v₀ : ι}
    (hw : ∀ b, EdgeReachable K v₀ b → b ≠ v₀ → w (bfsParent K v₀ b) b = 1)
    {a : ι} (ha : EdgeReachable K v₀ a) :
    edgeCocycleProd w ((bfsPathSystem K v₀).path a ha) = 1 := by
  suffices ∀ n a (ha : EdgeReachable K v₀ a), edgeDist K v₀ a = n →
      edgeCocycleProd w ((bfsPathSystem K v₀).path a ha) = 1 from this _ a ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha hn
    by_cases hne : a = v₀
    · subst hne
      rw [(bfsPathSystem K a).path_base]
      rfl
    · rw [bfsPathSystem_path ha hne, edgeCocycleProd_append, edgeCocycleProd_cons,
        edgeCocycleProd_nil, hw a ha hne,
        ih _ (by have := (bfsParent_spec ha hne).2.2; omega) _ _ rfl]
      group

/-! ### Cocycles from increasing triangles -/

section LinearOrder

variable [LinearOrder ι]

/-- A function `w` with `w a a = 1` and `w b a = (w a b)⁻¹` is a cocycle as soon as
`w a b * w b c = w a c` holds for the triangles `a < b < c`. -/
theorem IsEdgeCocycle.of_lt {G : Type*} [Group G] {w : ι → ι → G} (h_self : ∀ a, w a a = 1)
    (h_symm : ∀ a b, a < b → w b a = (w a b)⁻¹)
    (h_tri : ∀ a b c, a < b → b < c → K.IsTriangle a b c → w a b * w b c = w a c) :
    IsEdgeCocycle K w := by
  have sym : ∀ a b, w b a = (w a b)⁻¹ := by
    intro a b
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact h_symm a b hab
    · rw [h_self, inv_one]
    · rw [h_symm b a hab, inv_inv]
  intro a b c ht
  rcases lt_trichotomy a b with hab | rfl | hab
  · rcases lt_trichotomy b c with hbc | rfl | hbc
    · exact h_tri a b c hab hbc ht
    · rw [h_self, mul_one]
    · rcases lt_trichotomy a c with hac | rfl | hac
      · have hk := h_tri a c b hac hbc ht.perm₂₁₃.perm₂₃₁
        rw [sym c b, ← hk]
        group
      · rw [h_self, sym b a, inv_mul_cancel]
      · have hk := h_tri c a b hac hab ht.perm₂₃₁.perm₂₃₁
        rw [sym c b, ← hk, sym c a]
        group
  · rw [h_self, one_mul]
  · rcases lt_trichotomy b c with hbc | rfl | hbc
    · rcases lt_trichotomy a c with hac | rfl | hac
      · have hk := h_tri b a c hab hac ht.perm₂₁₃
        rw [sym b a, ← hk]
        group
      · rw [h_self, sym b a, inv_mul_cancel]
      · have hk := h_tri b c a hbc hac ht.perm₂₃₁
        rw [sym b a, ← hk, sym c a]
        group
    · rw [h_self, mul_one]
    · have hk := h_tri c b a hbc hab ht.perm₂₁₃.perm₂₃₁.perm₂₃₁
      rw [sym b a, sym c b, sym c a, ← hk]
      group

/-! ### The presentation -/

variable (K) in
/-- The generators: edges `ab`, `a < b`, of the component of `v₀` outside the breadth-first
tree. -/
abbrev EdgeGen (v₀ : ι) : Type u :=
  {e : ι × ι //
    e.1 < e.2 ∧ K.IsEdge e.1 e.2 ∧ EdgeReachable K v₀ e.1 ∧ ¬ IsBfsTreeEdge K v₀ e.1 e.2}

open Classical in
variable (K) in
/-- The letter of an edge `ab`, `a < b`: its generator, or `1` for tree edges and non-edges. -/
noncomputable def edgeLetter (v₀ a b : ι) : FreeGroup (EdgeGen K v₀) :=
  if h : a < b ∧ K.IsEdge a b ∧ EdgeReachable K v₀ a ∧ ¬ IsBfsTreeEdge K v₀ a b then
    FreeGroup.of ⟨(a, b), h⟩ else 1

variable (K) in
/-- The relators: `x_ab · x_bc · x_ac⁻¹` for the triangles `a < b < c` of the component
of `v₀`. -/
def edgeRels (v₀ : ι) : Set (FreeGroup (EdgeGen K v₀)) :=
  {r | ∃ a b c, a < b ∧ b < c ∧ K.IsTriangle a b c ∧ EdgeReachable K v₀ a ∧
    r = edgeLetter K v₀ a b * edgeLetter K v₀ b c * (edgeLetter K v₀ a c)⁻¹}

variable {v₀ : ι}

open Classical in
/-- The loop of an edge `ab` of the component of `v₀` along the tree, and `1` otherwise. -/
noncomputable def bfsTreeLoop (v₀ a b : ι) : K.EdgePathGroup v₀ :=
  if h : EdgeReachable K v₀ a ∧ K.IsEdge a b then (bfsPathSystem K v₀).elem h.1 h.2 else 1

omit [LinearOrder ι] in
theorem bfsTreeLoop_eq {a b : ι} (ha : EdgeReachable K v₀ a) (h : K.IsEdge a b) :
    bfsTreeLoop (K := K) v₀ a b = (bfsPathSystem K v₀).elem ha h := by
  unfold bfsTreeLoop
  split_ifs with h'
  · rfl
  · exact absurd ⟨ha, h⟩ h'

theorem lift_edgeLetter {a b : ι} (hab : a < b) :
    FreeGroup.lift (fun g : EdgeGen K v₀ => (bfsPathSystem K v₀).elem g.2.2.2.1 g.2.2.1)
      (edgeLetter K v₀ a b) = bfsTreeLoop v₀ a b := by
  unfold edgeLetter
  split_ifs with h
  · rw [FreeGroup.lift_apply_of, bfsTreeLoop_eq h.2.2.1 h.2.1]
  · rw [map_one]
    unfold bfsTreeLoop
    split_ifs with h'
    · exact (elem_bfsPathSystem_of_isBfsTreeEdge h'.1 h'.2
        (by_contra fun ht => h ⟨hab, h'.2, h'.1, ht⟩)).symm
    · rfl

/-- The homomorphism sending a generator to its loop. -/
noncomputable def edgePresentationHom (K : AbstractSimplicialComplex ι) (v₀ : ι) :
    PresentedGroup (edgeRels K v₀) →* K.EdgePathGroup v₀ :=
  PresentedGroup.toGroup (f := fun g : EdgeGen K v₀ => (bfsPathSystem K v₀).elem g.2.2.2.1 g.2.2.1)
    (by
      rintro r ⟨a, b, c, hab, hbc, ht, ha, rfl⟩
      rw [map_mul, map_mul, map_inv, lift_edgeLetter hab, lift_edgeLetter hbc,
        lift_edgeLetter (hab.trans hbc), bfsTreeLoop_eq ha ht.isEdge₁₂,
        bfsTreeLoop_eq (ha.of_isEdge ht.isEdge₁₂) ht.isEdge₂₃, bfsTreeLoop_eq ha ht.isEdge₁₃,
        (bfsPathSystem K v₀).elem_mul_elem ha ht.isEdge₁₂ ht.isEdge₂₃ ht.isEdge₁₃ ht,
        mul_inv_cancel])

/-- The cocycle of the generators, with values in the presented group. -/
noncomputable def edgeCocycle (v₀ a b : ι) : PresentedGroup (edgeRels K v₀) :=
  if a < b then PresentedGroup.mk _ (edgeLetter K v₀ a b)
  else if b < a then (PresentedGroup.mk _ (edgeLetter K v₀ b a))⁻¹ else 1

theorem edgeCocycle_of_lt {a b : ι} (hab : a < b) :
    edgeCocycle (K := K) v₀ a b = PresentedGroup.mk _ (edgeLetter K v₀ a b) := by
  simp [edgeCocycle, hab]

theorem edgeCocycle_of_gt {a b : ι} (hab : b < a) :
    edgeCocycle (K := K) v₀ a b = (PresentedGroup.mk _ (edgeLetter K v₀ b a))⁻¹ := by
  simp [edgeCocycle, hab, not_lt_of_gt hab]

theorem isEdgeCocycle_edgeCocycle : IsEdgeCocycle K (edgeCocycle (K := K) v₀) := by
  refine IsEdgeCocycle.of_lt (fun a => by simp [edgeCocycle])
    (fun a b hab => by rw [edgeCocycle_of_gt hab, edgeCocycle_of_lt hab]) ?_
  intro a b c hab hbc ht
  rw [edgeCocycle_of_lt hab, edgeCocycle_of_lt hbc, edgeCocycle_of_lt (hab.trans hbc)]
  by_cases ha : EdgeReachable K v₀ a
  · have hr : edgeLetter K v₀ a b * edgeLetter K v₀ b c * (edgeLetter K v₀ a c)⁻¹ ∈
        edgeRels K v₀ := ⟨a, b, c, hab, hbc, ht, ha, rfl⟩
    have := PresentedGroup.one_of_mem hr
    rw [map_mul, map_mul, map_inv] at this
    exact mul_inv_eq_one.mp this
  · have hb : ¬ EdgeReachable K v₀ b := fun hb => ha (hb.of_isEdge ht.isEdge₁₂.symm)
    have e : ∀ x y, ¬ EdgeReachable K v₀ x → edgeLetter K v₀ x y = 1 := fun x y hx => by
      unfold edgeLetter
      split_ifs with h
      · exact absurd h.2.2.1 hx
      · rfl
    rw [e a b ha, e b c hb, e a c ha, map_one, one_mul]

/-- The inverse homomorphism: the product of the generators along a loop. -/
noncomputable def edgePresentationInv (K : AbstractSimplicialComplex ι) (v₀ : ι) :
    K.EdgePathGroup v₀ →* PresentedGroup (edgeRels K v₀) :=
  isEdgeCocycle_edgeCocycle.edgePathGroupHom v₀

theorem edgeCocycle_bfsParent {b : ι} (hb : EdgeReachable K v₀ b) (hne : b ≠ v₀) :
    edgeCocycle (K := K) v₀ (bfsParent K v₀ b) b = 1 := by
  have e : ∀ x y, IsBfsTreeEdge K v₀ x y → edgeLetter K v₀ x y = 1 := fun x y hxy => by
    unfold edgeLetter
    split_ifs with h
    · exact absurd hxy h.2.2.2
    · rfl
  have ht : IsBfsTreeEdge K v₀ (bfsParent K v₀ b) b := Or.inl ⟨hb, hne, rfl⟩
  rcases lt_trichotomy (bfsParent K v₀ b) b with h | h | h
  · rw [edgeCocycle_of_lt h, e _ _ ht, map_one]
  · exact absurd h (bfsParent_ne hb hne)
  · rw [edgeCocycle_of_gt h, e _ _ ht.symm, map_one, inv_one]

theorem edgePresentationInv_elem {a b : ι} (ha : EdgeReachable K v₀ a) (h : K.IsEdge a b) :
    edgePresentationInv K v₀ ((bfsPathSystem K v₀).elem ha h) = edgeCocycle v₀ a b := by
  rw [edgePresentationInv, EdgePathSystem.elem, IsEdgeCocycle.edgePathGroupHom_mk,
    edgeCocycleProd_append, edgeCocycleProd_cons,
    isEdgeCocycle_edgeCocycle.edgeCocycleProd_reverse,
    edgeCocycleProd_bfsPath _ (fun _ hb hne => edgeCocycle_bfsParent hb hne),
    edgeCocycleProd_bfsPath _ (fun _ hb hne => edgeCocycle_bfsParent hb hne)]
  group

theorem edgePresentationInv_comp_hom :
    (edgePresentationInv K v₀).comp (edgePresentationHom K v₀) = MonoidHom.id _ := by
  ext g
  obtain ⟨⟨a, b⟩, hab, h, ha, ht⟩ := g
  rw [MonoidHom.comp_apply, MonoidHom.id_apply, edgePresentationHom, PresentedGroup.toGroup.of]
  rw [edgePresentationInv_elem, edgeCocycle_of_lt hab]
  unfold edgeLetter
  split_ifs with h'
  · rfl
  · exact absurd ⟨hab, h, ha, ht⟩ h'

theorem edgePresentationHom_surjective : Function.Surjective (edgePresentationHom K v₀) := by
  intro x
  have key := (bfsPathSystem K v₀).mem_of_forall_elem_mem (edgePresentationHom K v₀).range ?_ x
  · exact key
  intro a b ha h
  have hgen : ∀ {a b : ι}, a < b → (ha : EdgeReachable K v₀ a) → (h : K.IsEdge a b) →
      (bfsPathSystem K v₀).elem ha h ∈ (edgePresentationHom K v₀).range := by
    intro a b hab ha h
    refine ⟨PresentedGroup.mk _ (edgeLetter K v₀ a b), ?_⟩
    rw [← bfsTreeLoop_eq ha h, ← lift_edgeLetter hab]
    rfl
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact hgen hab ha h
  · rw [EdgePathSystem.elem_self]
    exact Subgroup.one_mem _
  · have hb := ha.of_isEdge h
    have e := (bfsPathSystem K v₀).elem_symm hb h.symm
    rw [show (bfsPathSystem K v₀).elem ha h = ((bfsPathSystem K v₀).elem hb h.symm)⁻¹ from e]
    exact Subgroup.inv_mem _ (hgen hab hb h.symm)

/-- The edge-path group of `K` at `v₀` is presented by the edges outside a spanning tree of the
component of `v₀` and the triangle relations. -/
noncomputable def edgePresentationEquiv (K : AbstractSimplicialComplex ι) (v₀ : ι) :
    PresentedGroup (edgeRels K v₀) ≃* K.EdgePathGroup v₀ :=
  MulEquiv.ofBijective (edgePresentationHom K v₀)
    ⟨Function.LeftInverse.injective (g := edgePresentationInv K v₀)
      (DFunLike.congr_fun edgePresentationInv_comp_hom), edgePresentationHom_surjective⟩

end LinearOrder

end TopComb
