module

public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Cocycles, simplicial maps and path systems for edge-path groups

Tools for computing the edge-path group `K.EdgePathGroup v₀` of an abstract simplicial complex
(PaperLib's combinatorial model of the fundamental group of its realization). The declarations
are in the namespace `TopComb`.

* A *cocycle* `w : ι → ι → G` with `w a b * w b c = w a c` for every triangle `{a, b, c}` of `K`
  (degenerate ones included, `IsEdgeCocycle`) gives a homomorphism `K.EdgePathGroup v₀ →* G`, the
  product of `w` along a loop (`IsEdgeCocycle.edgePathGroupHom`).
* A map of vertices sending faces into faces (`IsSimplicialVertexMap`) induces homomorphisms of
  edge-path groups (`IsSimplicialVertexMap.edgePathGroupHom`).
* A *path system* chooses an edge path `t a` from `v₀` to every vertex `a` reachable from `v₀`
  (`EdgeReachable`), with `t v₀` empty (`EdgePathSystem`). The loop `t a · ab · (t b)⁻¹` of an
  edge `ab` (`EdgePathSystem.elem`) satisfies the triangle relations, and every loop is the product
  of these loops along it (`EdgePathSystem.edgeCocycleProd_elem`); so they generate the edge-path
  group (`EdgePathSystem.mem_of_forall_elem_mem`).

From the formalization of arXiv:2109.11952.
-/

@[expose] public section

universe u u'

namespace TopComb

open AbstractSimplicialComplex

variable {ι : Type u} {K : AbstractSimplicialComplex ι}

/-! ### Products of a cocycle along edge paths -/

section EdgeCocycleProd

variable {G : Type*} [Group G] (w : ι → ι → G)

/-- The product of `w a b` over the edges `ab` of an edge path. -/
def edgeCocycleProd : ∀ {a b : ι}, K.EdgePath a b → G
  | _, _, .nil => 1
  | a, _, .cons (v := b) _ p => w a b * edgeCocycleProd p

@[simp]
theorem edgeCocycleProd_nil {a : ι} : edgeCocycleProd w (EdgePath.nil : K.EdgePath a a) = 1 := rfl

@[simp]
theorem edgeCocycleProd_cons {a b c : ι} (h : K.IsEdge a b) (p : K.EdgePath b c) :
    edgeCocycleProd w (EdgePath.cons h p) = w a b * edgeCocycleProd w p := rfl

@[simp]
theorem edgeCocycleProd_append {a b c : ι} (p : K.EdgePath a b) (q : K.EdgePath b c) :
    edgeCocycleProd w (p.append q) = edgeCocycleProd w p * edgeCocycleProd w q := by
  induction p with
  | nil => simp [EdgePath.nil_append]
  | cons h p ih => simp [EdgePath.cons_append, ih, mul_assoc]

end EdgeCocycleProd

/-- A cocycle on `K`: `w a b * w b c = w a c` whenever `a, b, c` lie in a common face. -/
def IsEdgeCocycle {G : Type*} [Group G] (K : AbstractSimplicialComplex ι) (w : ι → ι → G) :
    Prop :=
  ∀ a b c, K.IsTriangle a b c → w a b * w b c = w a c

namespace IsEdgeCocycle

variable {G : Type*} [Group G] {w : ι → ι → G}

theorem self_eq_one (hw : IsEdgeCocycle K w) (a : ι) : w a a = 1 := by
  have h := hw a a a ((K.isEdge_self a).isTriangle_left)
  simpa using h

theorem symm_eq_inv (hw : IsEdgeCocycle K w) {a b : ι} (h : K.IsEdge a b) :
    w b a = (w a b)⁻¹ := by
  have h' := hw a b a h.isTriangle_back
  rw [hw.self_eq_one] at h'
  exact eq_inv_of_mul_eq_one_right h'

theorem edgeCocycleProd_reverse (hw : IsEdgeCocycle K w) {a b : ι} (p : K.EdgePath a b) :
    edgeCocycleProd w p.reverse = (edgeCocycleProd w p)⁻¹ := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp [EdgePath.reverse_cons, ih, hw.symm_eq_inv h, mul_inv_rev]

theorem edgeCocycleProd_step (hw : IsEdgeCocycle K w) {a b : ι} {p q : K.EdgePath a b}
    (h : K.EdgePathStep p q) : edgeCocycleProd w p = edgeCocycleProd w q := by
  cases h with
  | loop_del p ha q => simp [hw.self_eq_one]
  | loop_ins p ha q => simp [hw.self_eq_one]
  | triangle_contract p hab hbc hac ht q =>
    simp [← hw _ _ _ ht, mul_assoc]
  | triangle_expand p hab hbc hac ht q =>
    simp [← hw _ _ _ ht, mul_assoc]

theorem edgeCocycleProd_homotopic (hw : IsEdgeCocycle K w) {a b : ι} {p q : K.EdgePath a b}
    (h : K.EdgePathHomotopic p q) : edgeCocycleProd w p = edgeCocycleProd w q := by
  rw [edgePathHomotopic_iff] at h
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (hw.edgeCocycleProd_step hstep)

/-- The homomorphism `K.EdgePathGroup v₀ →* G` of a cocycle: the product of `w` along a loop. -/
def edgePathGroupHom (hw : IsEdgeCocycle K w) (v₀ : ι) : K.EdgePathGroup v₀ →* G where
  toFun := EdgePathClass.lift (fun p => edgeCocycleProd w p) fun _ _ h =>
    hw.edgeCocycleProd_homotopic h
  map_one' := by
    rw [EdgePathGroup.one_def, EdgePathClass.id_def, EdgePathClass.lift_mk]
    rfl
  map_mul' x y := by
    induction x using EdgePathClass.ind with
    | hmk p =>
      induction y using EdgePathClass.ind with
      | hmk q =>
        rw [EdgePathGroup.mul_def, EdgePathClass.comp_mk, EdgePathClass.lift_mk,
          EdgePathClass.lift_mk, EdgePathClass.lift_mk, edgeCocycleProd_append]

@[simp]
theorem edgePathGroupHom_mk (hw : IsEdgeCocycle K w) {v₀ : ι} (p : K.EdgePath v₀ v₀) :
    hw.edgePathGroupHom v₀ (EdgePathClass.mk p) = edgeCocycleProd w p :=
  EdgePathClass.lift_mk _ _ p

end IsEdgeCocycle

/-! ### Simplicial maps -/

/-- A map of vertices sending every face of `K` into a face of `L`. -/
def IsSimplicialVertexMap {κ : Type u'} (K : AbstractSimplicialComplex ι)
    (L : AbstractSimplicialComplex κ) (f : ι → κ) : Prop :=
  ∀ σ ∈ K, ∃ τ ∈ L, ∀ a ∈ σ, f a ∈ τ

namespace IsSimplicialVertexMap

variable {κ : Type u'} {L : AbstractSimplicialComplex κ} {f : ι → κ}

theorem isEdge (hf : IsSimplicialVertexMap K L f) {a b : ι} (h : K.IsEdge a b) :
    L.IsEdge (f a) (f b) := by
  obtain ⟨σ, hσ, ha, hb⟩ := K.isEdge_iff.mp h
  obtain ⟨τ, hτ, hστ⟩ := hf σ hσ
  exact L.isEdge_iff.mpr ⟨τ, hτ, hστ a ha, hστ b hb⟩

theorem isTriangle (hf : IsSimplicialVertexMap K L f) {a b c : ι} (h : K.IsTriangle a b c) :
    L.IsTriangle (f a) (f b) (f c) := by
  obtain ⟨σ, hσ, ha, hb, hc⟩ := K.isTriangle_iff.mp h
  obtain ⟨τ, hτ, hστ⟩ := hf σ hσ
  exact L.isTriangle_iff.mpr ⟨τ, hτ, hστ a ha, hστ b hb, hστ c hc⟩

/-- The image of an edge path under a simplicial map. -/
def edgePath (hf : IsSimplicialVertexMap K L f) :
    ∀ {a b : ι}, K.EdgePath a b → L.EdgePath (f a) (f b)
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (hf.isEdge h) (edgePath hf p)

@[simp]
theorem edgePath_nil (hf : IsSimplicialVertexMap K L f) {a : ι} :
    hf.edgePath (EdgePath.nil : K.EdgePath a a) = .nil := rfl

@[simp]
theorem edgePath_cons (hf : IsSimplicialVertexMap K L f) {a b c : ι} (h : K.IsEdge a b)
    (p : K.EdgePath b c) : hf.edgePath (EdgePath.cons h p) = .cons (hf.isEdge h) (hf.edgePath p) :=
  rfl

@[simp]
theorem edgePath_append (hf : IsSimplicialVertexMap K L f) {a b c : ι} (p : K.EdgePath a b)
    (q : K.EdgePath b c) : hf.edgePath (p.append q) = (hf.edgePath p).append (hf.edgePath q) := by
  induction p with
  | nil => simp [EdgePath.nil_append]
  | cons h p ih => simp [EdgePath.cons_append, ih]

@[simp]
theorem edgePath_reverse (hf : IsSimplicialVertexMap K L f) {a b : ι} (p : K.EdgePath a b) :
    hf.edgePath p.reverse = (hf.edgePath p).reverse := by
  induction p with
  | nil => simp
  | cons h p ih => simp [EdgePath.reverse_cons, ih]

theorem edgeCocycleProd_edgePath {G : Type*} [Group G] (hf : IsSimplicialVertexMap K L f)
    (w : κ → κ → G) {a b : ι} (p : K.EdgePath a b) :
    edgeCocycleProd w (hf.edgePath p) = edgeCocycleProd (fun x y => w (f x) (f y)) p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [ih]

theorem edgePathStep (hf : IsSimplicialVertexMap K L f) {a b : ι} {p q : K.EdgePath a b}
    (h : K.EdgePathStep p q) : L.EdgePathStep (hf.edgePath p) (hf.edgePath q) := by
  cases h with
  | loop_del p ha q =>
    simpa using EdgePathStep.loop_del (hf.edgePath p) (hf.isEdge ha) (hf.edgePath q)
  | loop_ins p ha q =>
    simpa using EdgePathStep.loop_ins (hf.edgePath p) (hf.isEdge ha) (hf.edgePath q)
  | triangle_contract p hab hbc hac ht q =>
    simpa using EdgePathStep.triangle_contract (hf.edgePath p) (hf.isEdge hab) (hf.isEdge hbc)
      (hf.isEdge hac) (hf.isTriangle ht) (hf.edgePath q)
  | triangle_expand p hab hbc hac ht q =>
    simpa using EdgePathStep.triangle_expand (hf.edgePath p) (hf.isEdge hab) (hf.isEdge hbc)
      (hf.isEdge hac) (hf.isTriangle ht) (hf.edgePath q)

theorem edgePathHomotopic (hf : IsSimplicialVertexMap K L f) {a b : ι} {p q : K.EdgePath a b}
    (h : K.EdgePathHomotopic p q) : L.EdgePathHomotopic (hf.edgePath p) (hf.edgePath q) := by
  rw [edgePathHomotopic_iff] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hf.edgePathStep hstep)

/-- The image of an edge-path class under a simplicial map. -/
def edgePathClass (hf : IsSimplicialVertexMap K L f) {a b : ι} :
    K.EdgePathClass a b → L.EdgePathClass (f a) (f b) :=
  EdgePathClass.lift (fun p => EdgePathClass.mk (hf.edgePath p)) fun _ _ h =>
    EdgePathClass.sound (hf.edgePathHomotopic h)

@[simp]
theorem edgePathClass_mk (hf : IsSimplicialVertexMap K L f) {a b : ι} (p : K.EdgePath a b) :
    hf.edgePathClass (EdgePathClass.mk p) = EdgePathClass.mk (hf.edgePath p) :=
  EdgePathClass.lift_mk _ _ p

theorem edgePathClass_comp (hf : IsSimplicialVertexMap K L f) {a b c : ι}
    (x : K.EdgePathClass a b) (y : K.EdgePathClass b c) :
    hf.edgePathClass (EdgePathClass.comp x y) =
      EdgePathClass.comp (hf.edgePathClass x) (hf.edgePathClass y) := by
  induction x using EdgePathClass.ind with
  | hmk p =>
    induction y using EdgePathClass.ind with
    | hmk q =>
      simp only [EdgePathClass.comp_mk, edgePathClass_mk, edgePath_append]

theorem edgePathClass_inv (hf : IsSimplicialVertexMap K L f) {a b : ι} (x : K.EdgePathClass a b) :
    hf.edgePathClass (EdgePathClass.inv x) = EdgePathClass.inv (hf.edgePathClass x) := by
  induction x using EdgePathClass.ind with
  | hmk p => simp only [EdgePathClass.inv_mk, edgePathClass_mk, edgePath_reverse]

theorem edgePathClass_ofEdge (hf : IsSimplicialVertexMap K L f) {a b : ι} (h : K.IsEdge a b) :
    hf.edgePathClass (EdgePathClass.ofEdge h) = EdgePathClass.ofEdge (hf.isEdge h) := by
  rw [EdgePathClass.ofEdge_def, EdgePathClass.ofEdge_def, edgePathClass_mk, EdgePath.single_def,
    EdgePath.single_def]
  rfl

/-- The homomorphism of edge-path groups induced by a simplicial map. -/
def edgePathGroupHom (hf : IsSimplicialVertexMap K L f) (v₀ : ι) :
    K.EdgePathGroup v₀ →* L.EdgePathGroup (f v₀) where
  toFun := hf.edgePathClass
  map_one' := by
    rw [EdgePathGroup.one_def, EdgePathGroup.one_def, EdgePathClass.id_def, EdgePathClass.id_def,
      edgePathClass_mk]
    rfl
  map_mul' := hf.edgePathClass_comp

@[simp]
theorem edgePathGroupHom_apply (hf : IsSimplicialVertexMap K L f) {v₀ : ι}
    (x : K.EdgePathGroup v₀) : hf.edgePathGroupHom v₀ x = hf.edgePathClass x := rfl

end IsSimplicialVertexMap

variable {κ : Type u'} {L : AbstractSimplicialComplex κ} {f : ι → κ}

/-- A one-edge path transported along an equality of its endpoint. -/
theorem edgePath_cast_cons_nil {a b b' : ι} (e : b = b') (h : K.IsEdge a b)
    (h' : K.IsEdge a b') : e ▸ (EdgePath.cons h .nil : K.EdgePath a b) = .cons h' .nil := by
  subst e
  rfl

/-! ### Reachability and path systems -/

variable (K) in
/-- `a` is joined to `v₀` by an edge path. -/
def EdgeReachable (v₀ a : ι) : Prop := Nonempty (K.EdgePath v₀ a)

theorem EdgeReachable.refl (v₀ : ι) : EdgeReachable K v₀ v₀ := ⟨.nil⟩

theorem EdgeReachable.of_isEdge {v₀ a b : ι} (ha : EdgeReachable K v₀ a) (h : K.IsEdge a b) :
    EdgeReachable K v₀ b :=
  ha.elim fun p => ⟨p.append (.cons h .nil)⟩

theorem EdgeReachable.of_path {v₀ a b : ι} (ha : EdgeReachable K v₀ a) (p : K.EdgePath a b) :
    EdgeReachable K v₀ b :=
  ha.elim fun q => ⟨q.append p⟩

theorem EdgeReachable.map (hf : IsSimplicialVertexMap K L f) {v₀ a : ι}
    (ha : EdgeReachable K v₀ a) : EdgeReachable L (f v₀) (f a) :=
  ha.elim fun p => ⟨hf.edgePath p⟩

variable (K) in
/-- A path system at `v₀`: an edge path from `v₀` to every vertex reachable from `v₀`, empty at
`v₀`. -/
structure EdgePathSystem (v₀ : ι) where
  /-- The chosen path from `v₀` to `a`. -/
  path : ∀ a, EdgeReachable K v₀ a → K.EdgePath v₀ a
  path_base : path v₀ (EdgeReachable.refl v₀) = .nil

namespace EdgePathSystem

variable {v₀ : ι} (P : EdgePathSystem K v₀)

/-- The loop `t a · ab · (t b)⁻¹` of an edge `ab` with `a` reachable. -/
def elem {a b : ι} (ha : EdgeReachable K v₀ a) (h : K.IsEdge a b) : K.EdgePathGroup v₀ :=
  EdgePathClass.mk ((P.path a ha).append (.cons h (P.path b (ha.of_isEdge h)).reverse))

theorem elem_eq {a b : ι} (ha : EdgeReachable K v₀ a) (h : K.IsEdge a b) :
    P.elem ha h = EdgePathClass.comp (EdgePathClass.mk (P.path a ha))
      (EdgePathClass.comp (EdgePathClass.ofEdge h)
        (EdgePathClass.inv (EdgePathClass.mk (P.path b (ha.of_isEdge h))))) := by
  simp only [elem, ← EdgePathClass.comp_mk, EdgePathClass.mk_cons, ← EdgePathClass.inv_mk]

/-- The loops of the edges of a triangle satisfy the triangle relation. -/
theorem elem_mul_elem {a b c : ι} (ha : EdgeReachable K v₀ a) (hab : K.IsEdge a b)
    (hbc : K.IsEdge b c) (hac : K.IsEdge a c) (ht : K.IsTriangle a b c) :
    P.elem ha hab * P.elem (ha.of_isEdge hab) hbc = P.elem ha hac := by
  simp only [EdgePathGroup.mul_def, elem_eq, EdgePathClass.comp_assoc]
  congr 1
  rw [← EdgePathClass.comp_assoc (EdgePathClass.inv _) (EdgePathClass.mk _),
    EdgePathClass.inv_comp, EdgePathClass.id_comp, ← EdgePathClass.comp_assoc,
    EdgePathClass.ofEdge_comp_ofEdge hab hbc hac ht]

theorem elem_self {a : ι} (ha : EdgeReachable K v₀ a) (h : K.IsEdge a a) : P.elem ha h = 1 := by
  rw [elem_eq, show EdgePathClass.ofEdge h = EdgePathClass.ofEdge (K.isEdge_self a) from rfl,
    EdgePathClass.ofEdge_self, EdgePathClass.id_comp, EdgePathClass.comp_inv]
  rfl

theorem elem_eq_one_of_eq {a b : ι} (ha : EdgeReachable K v₀ a) (h : K.IsEdge a b) (e : a = b) :
    P.elem ha h = 1 := by
  subst e
  exact P.elem_self ha h

theorem elem_symm {a b : ι} (ha : EdgeReachable K v₀ a) (h : K.IsEdge a b) :
    P.elem (ha.of_isEdge h) h.symm = (P.elem ha h)⁻¹ := by
  have := P.elem_mul_elem ha h h.symm (K.isEdge_self a) h.isTriangle_back
  rw [P.elem_self] at this
  exact eq_inv_of_mul_eq_one_right this

/-- The loop of an edge `ab` of the path system's tree is trivial: if `t b = t a · ab`, then
`elem ab = 1`. -/
theorem elem_eq_one {a b : ι} (ha : EdgeReachable K v₀ a) (h : K.IsEdge a b)
    (hp : P.path b (ha.of_isEdge h) = (P.path a ha).append (.cons h .nil)) : P.elem ha h = 1 := by
  rw [elem_eq, hp, ← EdgePathClass.comp_mk, EdgePathClass.mk_cons, ← EdgePathClass.id_def,
    EdgePathClass.comp_id, ← EdgePathClass.comp_assoc, EdgePathClass.comp_inv]
  rfl

/-- Telescoping: the product of the loops `elem` along an edge path `p` from `a` to `b` is the
class of `t a · p · (t b)⁻¹`. -/
theorem edgeCocycleProd_elem {G : Type*} [Group G] (φ : K.EdgePathGroup v₀ →* G) (w : ι → ι → G)
    (hw : ∀ a b (ha : EdgeReachable K v₀ a) (h : K.IsEdge a b), w a b = φ (P.elem ha h))
    {a b : ι} (ha : EdgeReachable K v₀ a) (p : K.EdgePath a b) :
    edgeCocycleProd w p = φ (EdgePathClass.comp (EdgePathClass.mk (P.path a ha))
      (EdgePathClass.comp (EdgePathClass.mk p)
        (EdgePathClass.inv (EdgePathClass.mk (P.path b (ha.of_path p)))))) := by
  induction p with
  | nil =>
    simp only [edgeCocycleProd_nil]
    rw [← EdgePathClass.id_def, EdgePathClass.id_comp, EdgePathClass.comp_inv]
    exact φ.map_one.symm
  | @cons a c b h p ih =>
    rw [edgeCocycleProd_cons, ih (ha.of_isEdge h), hw a c ha h, ← φ.map_mul]
    congr 1
    rw [EdgePathGroup.mul_def, elem_eq]
    simp only [EdgePathClass.comp_assoc, EdgePathClass.mk_cons]
    congr 2
    rw [← EdgePathClass.comp_assoc (EdgePathClass.inv _) (EdgePathClass.mk _),
      EdgePathClass.inv_comp, EdgePathClass.id_comp]

/-- A loop is the product of the loops `elem` along it. -/
theorem mk_eq_edgeCocycleProd {G : Type*} [Group G] (φ : K.EdgePathGroup v₀ →* G) (w : ι → ι → G)
    (hw : ∀ a b (ha : EdgeReachable K v₀ a) (h : K.IsEdge a b), w a b = φ (P.elem ha h))
    (p : K.EdgePath v₀ v₀) : φ (EdgePathClass.mk p) = edgeCocycleProd w p := by
  rw [P.edgeCocycleProd_elem φ w hw (EdgeReachable.refl v₀) p]
  congr 1
  rw [P.path_base, ← EdgePathClass.id_def, EdgePathClass.id_comp, EdgePathClass.inv_id,
    EdgePathClass.comp_id]

/-- The loops `elem` generate the edge-path group. -/
theorem mem_of_forall_elem_mem (H : Subgroup (K.EdgePathGroup v₀))
    (hH : ∀ a b (ha : EdgeReachable K v₀ a) (h : K.IsEdge a b), P.elem ha h ∈ H)
    (x : K.EdgePathGroup v₀) : x ∈ H := by
  induction x using EdgePathClass.ind with
  | hmk p =>
    -- products of elements of `H` along `p`
    have key : ∀ {a b : ι} (ha : EdgeReachable K v₀ a) (q : K.EdgePath a b),
        EdgePathClass.comp (EdgePathClass.mk (P.path a ha))
          (EdgePathClass.comp (EdgePathClass.mk q)
            (EdgePathClass.inv (EdgePathClass.mk (P.path b (ha.of_path q))))) ∈ H := by
      intro a b ha q
      induction q with
      | nil =>
        rw [← EdgePathClass.id_def, EdgePathClass.id_comp, EdgePathClass.comp_inv]
        exact H.one_mem
      | @cons a c b h q ih =>
        have e : EdgePathClass.comp (EdgePathClass.mk (P.path a ha))
            (EdgePathClass.comp (EdgePathClass.mk (.cons h q))
              (EdgePathClass.inv (EdgePathClass.mk (P.path b (ha.of_path (.cons h q)))))) =
            P.elem ha h * EdgePathClass.comp (EdgePathClass.mk (P.path c (ha.of_isEdge h)))
              (EdgePathClass.comp (EdgePathClass.mk q)
                (EdgePathClass.inv (EdgePathClass.mk
                  (P.path b ((ha.of_isEdge h).of_path q))))) := by
          rw [EdgePathGroup.mul_def, elem_eq]
          simp only [EdgePathClass.comp_assoc, EdgePathClass.mk_cons]
          congr 2
          rw [← EdgePathClass.comp_assoc (EdgePathClass.inv _) (EdgePathClass.mk _),
            EdgePathClass.inv_comp, EdgePathClass.id_comp]
        rw [e]
        exact H.mul_mem (hH a c ha h) (ih (ha.of_isEdge h))
    have := key (EdgeReachable.refl v₀) p
    rwa [P.path_base, ← EdgePathClass.id_def, EdgePathClass.id_comp, EdgePathClass.inv_id,
      EdgePathClass.comp_id] at this

end EdgePathSystem

end TopComb
