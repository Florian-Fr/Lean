module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Graphs with loops, products and power graphs

`TopComb.LoopGraph V` is a graph on the vertex set `V` in which loops are allowed: a symmetric
relation on `V`. Mathlib's `SimpleGraph V` excludes loops, and `Digraph V` is not symmetric.

**Relations first.** Homomorphisms, products and power graphs are defined for arbitrary relations
`r : V → V → Prop` and `s : W → W → Prop`, with Mathlib's `r →r s` (`RelHom`) as homomorphisms. They
apply at once to simple graphs (`G.Adj`; `G →g H` is `G.Adj →r H.Adj` by definition), to directed
graphs and to `LoopGraph`s. The Hom complexes (`TopComb.Hom.Cells`) and their spaces
(`TopComb.HomComplex.HomSp`) are defined for relations in the same way, so every statement about
them holds for the three kinds of graphs. The structure `LoopGraph` serves statements that need the
symmetry or speak of all graphs (categories, complements).

## Relations

* `prodRel r s`: the categorical (direct, tensor) product on `V × W`: both coordinates are related.
  `prodRel.homEquiv` is its universal property.
* `powRel s r`: the power `s^r` on `V → W`: `f` and `g` are related if `r a b` implies
  `s (f a) (g b)`. `powRel.curry` is the exponential law
  `(prodRel t r →r s) ≃ (t →r powRel s r)`; the elements related to themselves are the
  homomorphisms `r →r s` (`powRel.self_iff`).
* `loopRel`: the relation of the loop graph `K₁°` on one point, terminal for homomorphisms.

## Graphs with loops

* `LoopGraph.ofSimple`, `LoopGraph.toSimple`: a simple graph as a graph with loops, and the simple
  graph obtained by deleting the loops; `LoopGraph.IsLoopless`.
* `LoopGraph.Hom`, `LoopGraph.Iso`: abbreviations for homomorphisms and isomorphisms of the
  adjacency relations.
* `LoopGraph.complete n`, `LoopGraph.loop`: the graphs `K_n` and `K₁°`;
  `LoopGraph.homCompleteEquiv`: homomorphisms to `K_n` are the colourings with `n` colours.
* `LoopGraph.prod`, `LoopGraph.pow`, `LoopGraph.strongCompl`, `LoopGraph.comap`, `LoopGraph.induce`:
  products, powers, the complement in which loops are complemented as well, and induced subgraphs.

The categories of graphs and the statement that `LoopGraph.prod` is the categorical product are in
`TopComb.Graph.LoopGraphCat`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definitions 4.23 (p. 66), 9.20
  (p. 140), 18.18 (p. 321) and 20.4 (p. 352).
* L. Lovász, *Operations with structures*, Acta Math. Acad. Sci. Hungar. 18 (1967), for products and
  powers of graphs.
-/

@[expose] public section

namespace TopComb

variable {V V' W W' X : Type*}

/-- The adjacency relation of a simple graph is symmetric. -/
instance symm_adj (G : SimpleGraph V) : Std.Symm G.Adj := G.symm

/-- The adjacency relation of a simple graph has no loops. -/
instance irrefl_adj (G : SimpleGraph V) : Std.Irrefl G.Adj := G.loopless

/-! ### Products of relations -/

/-- The categorical product of two relations, on `V × W`: two pairs are related if both coordinates
are. For graphs this is the direct or tensor product. -/
def prodRel (r : V → V → Prop) (s : W → W → Prop) : V × W → V × W → Prop :=
  fun p q => r p.1 q.1 ∧ s p.2 q.2

namespace prodRel

variable {r : V → V → Prop} {r' : V' → V' → Prop} {s : W → W → Prop} {s' : W' → W' → Prop}
  {t : X → X → Prop}

theorem iff {p q : V × W} : prodRel r s p q ↔ r p.1 q.1 ∧ s p.2 q.2 := Iff.rfl

instance [DecidableRel r] [DecidableRel s] : DecidableRel (prodRel r s) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

instance symm [Std.Symm r] [Std.Symm s] : Std.Symm (prodRel r s) :=
  ⟨fun _ _ h => ⟨Std.Symm.symm _ _ h.1, Std.Symm.symm _ _ h.2⟩⟩

/-- A product has no loops if the first factor has none. -/
theorem irrefl_left [Std.Irrefl r] : Std.Irrefl (prodRel r s) :=
  ⟨fun p h => Std.Irrefl.irrefl p.1 h.1⟩

/-- A product has no loops if the second factor has none. -/
theorem irrefl_right [Std.Irrefl s] : Std.Irrefl (prodRel r s) :=
  ⟨fun p h => Std.Irrefl.irrefl p.2 h.2⟩

variable (r s) in
/-- The first projection of a product. -/
def fst : prodRel r s →r r := ⟨Prod.fst, fun h => h.1⟩

variable (r s) in
/-- The second projection of a product. -/
def snd : prodRel r s →r s := ⟨Prod.snd, fun h => h.2⟩

@[simp] theorem fst_apply (p : V × W) : fst r s p = p.1 := rfl

@[simp] theorem snd_apply (p : V × W) : snd r s p = p.2 := rfl

/-- The homomorphism to a product with given coordinates. -/
def lift (f : t →r r) (g : t →r s) : t →r prodRel r s :=
  ⟨fun x => (f x, g x), fun h => ⟨f.map_rel h, g.map_rel h⟩⟩

@[simp] theorem lift_apply (f : t →r r) (g : t →r s) (x : X) : lift f g x = (f x, g x) := rfl

@[simp] theorem fst_comp_lift (f : t →r r) (g : t →r s) : (fst r s).comp (lift f g) = f := rfl

@[simp] theorem snd_comp_lift (f : t →r r) (g : t →r s) : (snd r s).comp (lift f g) = g := rfl

/-- A homomorphism to a product is determined by its two coordinates. -/
theorem hom_ext {f g : t →r prodRel r s} (h₁ : (fst r s).comp f = (fst r s).comp g)
    (h₂ : (snd r s).comp f = (snd r s).comp g) : f = g :=
  RelHom.ext fun x => Prod.ext (DFunLike.congr_fun h₁ x) (DFunLike.congr_fun h₂ x)

variable (r s t) in
/-- **The universal property of the product**: homomorphisms to `prodRel r s` are the pairs of
homomorphisms to `r` and to `s`. -/
@[simps]
def homEquiv : (t →r prodRel r s) ≃ (t →r r) × (t →r s) where
  toFun f := ((fst r s).comp f, (snd r s).comp f)
  invFun p := lift p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- The product of two homomorphisms. -/
def map (f : r →r r') (g : s →r s') : prodRel r s →r prodRel r' s' :=
  lift (f.comp (fst r s)) (g.comp (snd r s))

@[simp] theorem map_apply (f : r →r r') (g : s →r s') (p : V × W) :
    map f g p = (f p.1, g p.2) := rfl

variable (r s) in
/-- The product is commutative. -/
def swap : prodRel r s ≃r prodRel s r where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := and_comm

@[simp] theorem swap_apply (p : V × W) : swap r s p = p.swap := rfl

end prodRel

/-! ### The loop graph `K₁°` -/

/-- The relation of the loop graph `K₁°`: one point, related to itself. -/
def loopRel : Unit → Unit → Prop := fun _ _ => True

instance : DecidableRel loopRel := fun _ _ => inferInstanceAs (Decidable True)

instance : Std.Symm loopRel := ⟨fun _ _ _ => trivial⟩

/-- Every relation has exactly one homomorphism to the loop graph `K₁°`. -/
instance (r : V → V → Prop) : Unique (r →r loopRel) where
  default := ⟨fun _ => (), fun _ => trivial⟩
  uniq _ := RelHom.ext fun _ => rfl

/-- The homomorphisms from the loop graph `K₁°` are the elements related to themselves. -/
@[simps]
def loopRelHomEquiv (s : W → W → Prop) : (loopRel →r s) ≃ {w // s w w} where
  toFun f := ⟨f (), f.map_rel trivial⟩
  invFun w := ⟨fun _ => w.1, fun _ => w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The loop graph `K₁°` is neutral for the product. -/
@[simps toEquiv]
def prodLoopRelIso (r : V → V → Prop) : prodRel r loopRel ≃r r where
  toEquiv := Equiv.prodPUnit V
  map_rel_iff' := (and_iff_left trivial).symm

/-! ### Powers -/

/-- The power `s^r` of two relations, on the maps `V → W`: `f` and `g` are related if `r a b`
implies `s (f a) (g b)`. For graphs this is the power graph `G^H`. -/
def powRel (s : W → W → Prop) (r : V → V → Prop) : (V → W) → (V → W) → Prop :=
  fun f g => ∀ a b, r a b → s (f a) (g b)

namespace powRel

variable {r : V → V → Prop} {r' : V' → V' → Prop} {s : W → W → Prop} {s' : W' → W' → Prop}
  {t : X → X → Prop}

theorem iff {f g : V → W} : powRel s r f g ↔ ∀ a b, r a b → s (f a) (g b) := Iff.rfl

instance symm [Std.Symm r] [Std.Symm s] : Std.Symm (powRel s r) :=
  ⟨fun _ _ h a b hab => Std.Symm.symm _ _ (h b a (Std.Symm.symm _ _ hab))⟩

/-- The elements of `s^r` that are related to themselves are the homomorphisms `r → s`: a vertex of
the power graph has a loop if and only if it is a homomorphism. -/
theorem self_iff {f : V → W} : powRel s r f f ↔ ∃ φ : r →r s, ⇑φ = f :=
  ⟨fun h => ⟨⟨f, h _ _⟩, rfl⟩, by rintro ⟨φ, rfl⟩ a b h; exact φ.map_rel h⟩

/-- Evaluation, `s^r × r → s`. -/
def eval (s : W → W → Prop) (r : V → V → Prop) : prodRel (powRel s r) r →r s :=
  ⟨fun p => p.1 p.2, fun h => h.1 _ _ h.2⟩

@[simp] theorem eval_apply (p : (V → W) × V) : eval s r p = p.1 p.2 := rfl

/-- **The exponential law**: homomorphisms `t × r → s` are the homomorphisms `t → s^r`. -/
def curry (t : X → X → Prop) (r : V → V → Prop) (s : W → W → Prop) :
    (prodRel t r →r s) ≃ (t →r powRel s r) where
  toFun f := ⟨fun x v => f (x, v), fun h _ _ hab => f.map_rel ⟨h, hab⟩⟩
  invFun g := ⟨fun p => g p.1 p.2, fun h => g.map_rel h.1 _ _ h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem curry_apply (f : prodRel t r →r s) (x : X) (v : V) :
    curry t r s f x v = f (x, v) := rfl

@[simp] theorem curry_symm_apply (g : t →r powRel s r) (p : X × V) :
    (curry t r s).symm g p = g p.1 p.2 := rfl

/-- The exponential law is evaluation after the product with the identity. -/
theorem eval_comp_map_curry (f : prodRel t r →r s) :
    (eval s r).comp (prodRel.map (curry t r s f) (RelHom.id r)) = f := rfl

/-- Powers are functorial in the base. -/
def map (r : V → V → Prop) (f : s →r s') : powRel s r →r powRel s' r :=
  ⟨fun g v => f (g v), fun h _ _ hab => f.map_rel (h _ _ hab)⟩

@[simp] theorem map_apply (f : s →r s') (g : V → W) (v : V) : map r f g v = f (g v) := rfl

/-- Powers are functorial in the exponent, contravariantly. -/
def comap (s : W → W → Prop) (f : r →r r') : powRel s r' →r powRel s r :=
  ⟨fun g v => g (f v), fun h _ _ hab => h _ _ (f.map_rel hab)⟩

@[simp] theorem comap_apply (f : r →r r') (g : V' → W) (v : V) : comap s f g v = g (f v) := rfl

end powRel

/-! ### Graphs with loops -/

/-- A graph on the vertex set `V` in which loops are allowed: a symmetric relation. -/
@[ext]
structure LoopGraph (V : Type*) where
  /-- The adjacency relation; `Adj v v` means that `v` has a loop. -/
  Adj : V → V → Prop
  /-- Adjacency is symmetric. -/
  symm : Std.Symm Adj := by infer_instance

namespace LoopGraph

attribute [instance] LoopGraph.symm

variable (G : LoopGraph V) (H : LoopGraph W)

variable {G} in
theorem adj_comm {a b : V} : G.Adj a b ↔ G.Adj b a := ⟨G.symm.symm _ _, G.symm.symm _ _⟩

variable {G} in
theorem adj_symm {a b : V} (h : G.Adj a b) : G.Adj b a := G.symm.symm _ _ h

theorem adj_injective : Function.Injective (LoopGraph.Adj : LoopGraph V → V → V → Prop) :=
  fun _ _ => LoopGraph.ext

/-- Graphs on `V` are ordered by inclusion of the edge sets. -/
instance : PartialOrder (LoopGraph V) := PartialOrder.lift LoopGraph.Adj adj_injective

theorem le_iff {G G' : LoopGraph V} : G ≤ G' ↔ ∀ a b, G.Adj a b → G'.Adj a b := Iff.rfl

/-- The least graph has no edges, the greatest graph has all edges and all loops. -/
instance : BoundedOrder (LoopGraph V) where
  top := ⟨fun _ _ => True, ⟨fun _ _ _ => trivial⟩⟩
  le_top _ _ _ _ := trivial
  bot := ⟨fun _ _ => False, ⟨fun _ _ h => h⟩⟩
  bot_le _ _ _ h := h.elim

@[simp] theorem top_adj (a b : V) : (⊤ : LoopGraph V).Adj a b := trivial

@[simp] theorem bot_adj (a b : V) : ¬ (⊥ : LoopGraph V).Adj a b := id

instance : Inhabited (LoopGraph V) := ⟨⊥⟩

/-! #### Homomorphisms -/

/-- The homomorphisms of graphs with loops: maps of vertices that send edges to edges. -/
abbrev Hom : Type _ := G.Adj →r H.Adj

/-- The isomorphisms of graphs with loops. -/
abbrev Iso : Type _ := G.Adj ≃r H.Adj

/-- A map `φ` is a graph homomorphism if and only if `(φ × φ)(E(G)) ⊆ E(H)`. -/
theorem exists_hom_iff {φ : V → W} : (∃ f : G.Hom H, ⇑f = φ) ↔
    Prod.map φ φ '' {e | G.Adj e.1 e.2} ⊆ {e | H.Adj e.1 e.2} := by
  constructor
  · rintro ⟨f, rfl⟩ _ ⟨e, he, rfl⟩
    exact f.map_rel he
  · exact fun h => ⟨⟨φ, fun {a b} hab => h ⟨(a, b), hab, rfl⟩⟩, rfl⟩

/-! #### Loops and simple graphs -/

/-- The vertices that have a loop. -/
def loops : Set V := {v | G.Adj v v}

@[simp] theorem mem_loops {v : V} : v ∈ G.loops ↔ G.Adj v v := Iff.rfl

/-- A graph is loopless if no vertex has a loop. -/
def IsLoopless : Prop := ∀ v, ¬ G.Adj v v

theorem isLoopless_iff_loops : G.IsLoopless ↔ G.loops = ∅ :=
  (Set.eq_empty_iff_forall_notMem (s := G.loops)).symm

/-- Homomorphisms send vertices with loops to vertices with loops. -/
theorem map_loops {G : LoopGraph V} {H : LoopGraph W} (f : G.Hom H) {v : V} (h : v ∈ G.loops) :
    f v ∈ H.loops := f.map_rel h

/-- A graph with a homomorphism to a loopless graph is loopless. -/
theorem IsLoopless.of_hom {G : LoopGraph V} {H : LoopGraph W} (hH : H.IsLoopless) (f : G.Hom H) :
    G.IsLoopless := fun _ h => hH _ (f.map_rel h)

/-- A simple graph as a graph with loops, without any loop. -/
@[simps]
def ofSimple (G : SimpleGraph V) : LoopGraph V := ⟨G.Adj, G.symm⟩

instance : Coe (SimpleGraph V) (LoopGraph V) := ⟨ofSimple⟩

/-- The simple graph obtained from a graph by deleting the loops. -/
@[simps]
def toSimple : SimpleGraph V where
  Adj a b := a ≠ b ∧ G.Adj a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, adj_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem isLoopless_ofSimple (G : SimpleGraph V) : (ofSimple G).IsLoopless := G.loopless.irrefl

@[simp] theorem toSimple_ofSimple (G : SimpleGraph V) : (ofSimple G).toSimple = G := by
  ext a b
  exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩

theorem ofSimple_injective : Function.Injective (ofSimple : SimpleGraph V → LoopGraph V) :=
  Function.LeftInverse.injective toSimple_ofSimple

theorem ofSimple_le_ofSimple {G G' : SimpleGraph V} : ofSimple G ≤ ofSimple G' ↔ G ≤ G' := Iff.rfl

/-- Deleting the loops gives the graph back if and only if there are no loops. -/
theorem ofSimple_toSimple_iff : ofSimple G.toSimple = G ↔ G.IsLoopless := by
  refine ⟨fun h => h ▸ isLoopless_ofSimple _, fun h => ?_⟩
  ext a b
  exact ⟨fun h' => h'.2, fun h' => ⟨fun hab => h a (hab ▸ h'), h'⟩⟩

/-- The loopless graphs are the simple graphs. -/
theorem isLoopless_iff_exists : G.IsLoopless ↔ ∃ G' : SimpleGraph V, ofSimple G' = G :=
  ⟨fun h => ⟨_, G.ofSimple_toSimple_iff.2 h⟩, by rintro ⟨G', rfl⟩; exact isLoopless_ofSimple G'⟩

/-! #### Complete graphs and the loop graph -/

/-- The complete graph `K_n` on `Fin n`; it has no loops. -/
abbrev complete (n : ℕ) : LoopGraph (Fin n) := ofSimple ⊤

theorem complete_adj {n : ℕ} {i j : Fin n} : (complete n).Adj i j ↔ i ≠ j := Iff.rfl

/-- The loop graph `K₁°`: one vertex with a loop. -/
def loop : LoopGraph Unit := ⟨loopRel, inferInstance⟩

/-- Every graph has exactly one homomorphism to the loop graph. -/
instance : Unique (G.Hom loop) := inferInstanceAs (Unique (G.Adj →r loopRel))

/-- Homomorphisms of a simple graph to the complete graph `K_n` are the colourings with `n`
colours. -/
def homCompleteEquiv (G : SimpleGraph V) (n : ℕ) :
    (ofSimple G).Hom (complete n) ≃ G.Coloring (Fin n) := Equiv.refl _

/-- A graph with loops has a homomorphism to a complete graph `K_n` if and only if it is loopless
and the simple graph is `n`-colourable. -/
theorem nonempty_hom_complete_iff {n : ℕ} :
    Nonempty (G.Hom (complete n)) ↔ G.IsLoopless ∧ G.toSimple.Colorable n := by
  constructor
  · rintro ⟨f⟩
    exact ⟨(isLoopless_ofSimple _).of_hom f, ⟨⟨f, fun h => f.map_rel h.2⟩⟩⟩
  · rintro ⟨h, ⟨c⟩⟩
    exact ⟨⟨c, fun {a b} hab => c.map_rel (a := a) (b := b) ⟨fun e => h a (e ▸ hab), hab⟩⟩⟩

/-! #### Induced subgraphs and complements -/

/-- The graph on `W` pulled back along a map `f : W → V`. -/
@[simps]
def comap (f : W → V) : LoopGraph W where
  Adj a b := G.Adj (f a) (f b)
  symm := ⟨fun _ _ h => adj_symm h⟩

/-- The subgraph induced by a set of vertices. -/
abbrev induce (S : Set V) : LoopGraph S := G.comap Subtype.val

/-- The inclusion of an induced subgraph. -/
def induceHom (S : Set V) : (G.induce S).Hom G := ⟨Subtype.val, id⟩

/-- The strong complement: two vertices, equal or not, are adjacent if and only if they are not
adjacent in `G`. In particular the vertices without a loop get one. -/
@[simps]
def strongCompl : LoopGraph V where
  Adj a b := ¬ G.Adj a b
  symm := ⟨fun _ _ h h' => h (adj_symm h')⟩

@[simp] theorem strongCompl_strongCompl : G.strongCompl.strongCompl = G := by
  ext a b
  exact not_not

/-- The strong complement of `K_n` consists of `n` disjoint loops. -/
theorem strongCompl_complete_adj {n : ℕ} {i j : Fin n} :
    (complete n).strongCompl.Adj i j ↔ i = j := not_not

/-! #### Products and powers -/

/-- The direct product of two graphs: `(a, b)` and `(a', b')` are adjacent if `a`, `a'` are adjacent
and `b`, `b'` are adjacent. -/
def prod : LoopGraph (V × W) := ⟨prodRel G.Adj H.Adj, inferInstance⟩

@[simp] theorem prod_adj {p q : V × W} :
    (G.prod H).Adj p q ↔ G.Adj p.1 q.1 ∧ H.Adj p.2 q.2 := Iff.rfl

theorem loops_prod : (G.prod H).loops = G.loops ×ˢ H.loops := rfl

/-- The power graph `H^G`: the vertices are all maps `V(G) → V(H)`, and `f`, `g` are adjacent if
`(f a, g b)` is an edge of `H` for every edge `(a, b)` of `G`. -/
def pow (H : LoopGraph W) (G : LoopGraph V) : LoopGraph (V → W) :=
  ⟨powRel H.Adj G.Adj, inferInstance⟩

@[simp] theorem pow_adj {f g : V → W} :
    (H.pow G).Adj f g ↔ ∀ a b, G.Adj a b → H.Adj (f a) (g b) := Iff.rfl

/-- The vertices of `H^G` with a loop are the homomorphisms `G → H`. -/
theorem mem_loops_pow {f : V → W} : f ∈ (H.pow G).loops ↔ ∃ φ : G.Hom H, ⇑φ = f := powRel.self_iff

end LoopGraph

end TopComb
