module

public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import TopComb.Trisp.Basic

/-!
# Gluing data of trisps

The *gluing data* of a trisp is a semisimplicial set: a set `S_n` of `n`-simplices for every
`n ≥ 0` and a map `B_f : S_n → S_m` for every order-preserving injection `f : [m] → [n]`, with
`B_{f ∘ g} = B_g ∘ B_f` and `B_id = id`. In Lean it is a functor `SemiSimplexCategoryᵒᵖ ⥤ Type u`
(`TopComb.GluingData`), and `B_f` is `TopComb.GluingData.face`.

The simplicial set `S.toSSet` is obtained from gluing data `S` by adding degeneracies: its
`n`-simplices are the pairs of an order-preserving surjection `p : [n] → [k]` and a simplex in
`S_k`. Conversely, the nondegenerate simplices of a trisp form gluing data.

## Main definitions and statements

* `TopComb.GluingData`, `TopComb.GluingData.face`, `TopComb.GluingData.IsRegular`;
* `TopComb.GluingData.toSSet`: the simplicial set of gluing data; it is a trisp, and its
  nondegenerate simplices are the simplices of `S` (`TopComb.GluingData.nonDegenerateEquiv`);
* `TopComb.GluingData.homEquiv`, `TopComb.GluingData.adjunction`: maps `S.toSSet ⟶ X` are the maps
  of `S` to the semisimplicial set underlying `X`;
* `TopComb.gluingData`: the gluing data of a trisp, and `TopComb.gluingDataIso`: the trisp is
  recovered from it;
* `TopComb.gluingDataEquivalence`: gluing data are equivalent to trisps with those maps that send
  nondegenerate simplices to nondegenerate simplices;
* `TopComb.GluingData.nonsingular_toSSet_iff`, `TopComb.gluingData_isRegular_iff`: regular gluing
  data correspond to nonsingular simplicial sets.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 2.3.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite Limits

open scoped Simplicial

namespace TopComb

/-- The **gluing data** of a trisp: sets of `n`-simplices for `n ≥ 0`, and a map for every
order-preserving injection, compatible with composition and identities. -/
abbrev GluingData := SemiSimplexCategoryᵒᵖ ⥤ Type u

namespace GluingData

variable (S T : GluingData.{u})

/-- The set `S_n` of `n`-simplices of gluing data. -/
abbrev Simplex (n : ℕ) : Type u := S.obj (op ⦋n⦌ₛ)

variable {S T}

/-- The morphism of the semisimplex category given by an injective simplicial operator. -/
def faceHom {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [hf : Mono f] : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ :=
  @SemiSimplexCategory.homOfMono ⦋m⦌ₛ ⦋n⦌ₛ f hf

@[simp]
theorem toSimplexCategory_map_faceHom {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [hf : Mono f] :
    SemiSimplexCategory.toSimplexCategory.map (faceHom f) = f :=
  @SemiSimplexCategory.toSimplexCategory_map_homOfMono ⦋m⦌ₛ ⦋n⦌ₛ f hf

/-- The injective simplicial operator underlying a morphism of the semisimplex category. -/
def operator {m n : ℕ} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SemiSimplexCategory.toSimplexCategory.map f

instance {m n : ℕ} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : Mono (operator f) :=
  inferInstanceAs (Mono (SemiSimplexCategory.toSimplexCategory.map f))

/-- The gluing map `B_f : S_n → S_m` of an order-preserving injection `f : [m] → [n]`. -/
def face {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : S.Simplex n) : S.Simplex m :=
  S.map (faceHom f).op s

@[simp]
theorem operator_id (n : ℕ) : operator (𝟙 ⦋n⦌ₛ) = 𝟙 ⦋n⦌ :=
  CategoryTheory.Functor.map_id SemiSimplexCategory.toSimplexCategory _

@[simp]
theorem operator_comp {k m n : ℕ} (g : ⦋k⦌ₛ ⟶ ⦋m⦌ₛ) (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) :
    operator (g ≫ f) = operator g ≫ operator f :=
  CategoryTheory.Functor.map_comp SemiSimplexCategory.toSimplexCategory _ _

@[simp]
theorem operator_faceHom {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] : operator (faceHom f) = f :=
  toSimplexCategory_map_faceHom f

theorem face_eq_map {m n : ℕ} {f : ⦋m⦌ ⟶ ⦋n⦌} [Mono f] {g : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ}
    (h : operator g = f) (s : S.Simplex n) :
    face f s = S.map g.op s := by
  have : faceHom f = g := SemiSimplexCategory.toSimplexCategory.map_injective
    ((toSimplexCategory_map_faceHom f).trans h.symm)
  rw [face, this]

theorem map_op_eq_face {m n : ℕ} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (s : S.Simplex n) :
    S.map f.op s = face (operator f) s := (face_eq_map rfl s).symm

theorem face_eq_of_eq {m n : ℕ} {f g : ⦋m⦌ ⟶ ⦋n⦌} [Mono f] [Mono g] (h : f = g)
    (s : S.Simplex n) : face f s = face g s := by
  subst h; rfl

theorem face_id {n : ℕ} [Mono (𝟙 ⦋n⦌)] (s : S.Simplex n) : face (𝟙 ⦋n⦌) s = s := by
  rw [face_eq_map (g := 𝟙 ⦋n⦌ₛ) (operator_id n), op_id, Functor.map_id_apply]

theorem face_comp {k m n : ℕ} (g : ⦋k⦌ ⟶ ⦋m⦌) (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono g] [Mono f]
    [Mono (g ≫ f)] (s : S.Simplex n) : face (g ≫ f) s = face g (face f s) := by
  rw [face_eq_map (g := faceHom g ≫ faceHom f) (by simp), op_comp, Functor.map_comp_apply]
  rfl

theorem app_face (φ : S ⟶ T) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : S.Simplex n) :
    φ.app _ (face f s) = face f (φ.app _ s) :=
  NatTrans.naturality_apply φ _ s

/-- Gluing data from a sequence of sets `F n` and maps `B f : F n → F m`, for the order-preserving
injections `f` from `m + 1` to `n + 1` elements, that are compatible with composition and
identities. -/
def ofFaces (F : ℕ → Type u) (B : ∀ {m n : ℕ}, (Fin (m + 1) ↪o Fin (n + 1)) → F n → F m)
    (comp : ∀ {k m n : ℕ} (g : Fin (k + 1) ↪o Fin (m + 1)) (f : Fin (m + 1) ↪o Fin (n + 1))
      (s : F n), B (g.trans f) s = B g (B f s))
    (id : ∀ {n : ℕ} (s : F n), B (.refl _) s = s) : GluingData.{u} where
  obj n := F n.unop.len
  map f := ↾(B (SemiSimplexCategory.homEquiv f.unop))
  map_id _ := by
    ext s
    exact id s
  map_comp f g := by
    ext s
    have h := comp (SemiSimplexCategory.homEquiv g.unop) (SemiSimplexCategory.homEquiv f.unop) s
    rw [← SemiSimplexCategory.homEquiv_comp] at h
    exact h

/-- The gluing map of an order embedding. -/
def faceEmb {m n : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1)) (s : S.Simplex n) : S.Simplex m :=
  S.map (SemiSimplexCategory.homEquiv.symm f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ).op s

instance mono_mkHom {m n : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1)) :
    Mono (SimplexCategory.mkHom f.toOrderHom) := SimplexCategory.mono_iff_injective.mpr f.injective

theorem faceEmb_eq_face {m n : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1)) (s : S.Simplex n) :
    faceEmb f s = face (SimplexCategory.mkHom f.toOrderHom) s := (face_eq_map rfl s).symm

instance mono_const {n : ℕ} (i : Fin (n + 1)) : Mono (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) :=
  SimplexCategory.mono_iff_injective.mpr fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _

/-- The `i`-th vertex of a simplex. -/
def vertex {n : ℕ} (s : S.Simplex n) (i : Fin (n + 1)) : S.Simplex 0 :=
  face (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) s

theorem vertex_face {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : S.Simplex n) (i : Fin (m + 1)) :
    vertex (face f s) i = vertex s (f.toOrderHom i) := by
  rw [vertex, vertex, ← face_comp]
  exact face_eq_of_eq (SimplexCategory.const_comp _ _ _) s

variable (S) in
/-- Gluing data is **regular** if the vertices of every simplex are distinct. -/
def IsRegular : Prop := ∀ (n : ℕ) (s : S.Simplex n), Function.Injective (vertex s)

/-- In regular gluing data the faces of a simplex along different injections are different. -/
theorem IsRegular.face_injective (hS : S.IsRegular) {m n : ℕ} {s : S.Simplex n}
    {f g : ⦋m⦌ ⟶ ⦋n⦌} [Mono f] [Mono g] (h : face f s = face g s) : f = g := by
  ext i : 3
  apply hS n s
  rw [← vertex_face, ← vertex_face, h]

/-! ### Adding degeneracies -/

variable (S) in
/-- The simplices obtained from gluing data by adding degeneracies: a surjection `p : [n] → [k]`
and a `k`-simplex. -/
structure Deg (n : SimplexCategory) : Type u where
  /-- The dimension of the underlying simplex of the gluing data. -/
  len : ℕ
  /-- The order-preserving surjection. -/
  p : n ⟶ ⦋len⦌
  [epi : Epi p]
  /-- The underlying simplex of the gluing data. -/
  core : S.Simplex len

attribute [instance] Deg.epi

namespace Deg

theorem mk_face_eq {n : SimplexCategory} {a b : ℕ} (p : n ⟶ ⦋a⦌) [Epi p] (q : n ⟶ ⦋b⦌) [Epi q]
    (i : ⦋a⦌ ⟶ ⦋b⦌) [Mono i] (h : p ≫ i = q) (s : S.Simplex b) :
    (⟨a, p, face i s⟩ : S.Deg n) = ⟨b, q, s⟩ := by
  subst h
  have : Epi i := epi_of_epi p i
  have : IsIso i := isIso_of_mono_of_epi i
  obtain rfl : a = b := SimplexCategory.eq_of_isIso i
  obtain rfl := SimplexCategory.eq_id_of_isIso i
  simp [face_id]

/-- The action of a simplicial operator: the image of the composite operator is the new underlying
face. -/
def map {m n : SimplexCategory} (θ : m ⟶ n) (x : S.Deg n) : S.Deg m where
  len := (image (θ ≫ x.p)).len
  p := factorThruImage (θ ≫ x.p)
  epi := inferInstanceAs (Epi (factorThruImage (θ ≫ x.p)))
  core :=
    have : Mono (X := ⦋(image (θ ≫ x.p)).len⦌) (image.ι (θ ≫ x.p)) :=
      inferInstanceAs (Mono (image.ι (θ ≫ x.p)))
    face (m := (image (θ ≫ x.p)).len) (image.ι (θ ≫ x.p)) x.core

/-- The action can be computed from any factorization into a surjection and an injection. -/
theorem map_mk {m n : SimplexCategory} (θ : m ⟶ n) {a b : ℕ} (p : n ⟶ ⦋a⦌) [Epi p]
    (s : S.Simplex a) (e : m ⟶ ⦋b⦌) [Epi e] (i : ⦋b⦌ ⟶ ⦋a⦌) [Mono i] (h : e ≫ i = θ ≫ p) :
    map θ ⟨a, p, s⟩ = ⟨b, e, face i s⟩ := by
  let F : MonoFactorisation (θ ≫ p) := { I := ⦋b⦌, m := i, e := e, fac := h }
  let j : ⦋(image (θ ≫ p)).len⦌ ⟶ ⦋b⦌ := image.lift F
  have hj : j ≫ i = image.ι (θ ≫ p) := image.lift_fac F
  have : Mono j := inferInstanceAs (Mono (image.lift F))
  have : Mono (X := ⦋(image (θ ≫ p)).len⦌) (image.ι (θ ≫ p)) :=
    inferInstanceAs (Mono (image.ι (θ ≫ p)))
  have : Epi (Y := ⦋(image (θ ≫ p)).len⦌) (factorThruImage (θ ≫ p)) :=
    inferInstanceAs (Epi (factorThruImage (θ ≫ p)))
  have : Mono (j ≫ i) := mono_comp j i
  rw [← mk_face_eq (S := S) (factorThruImage (θ ≫ p) : _ ⟶ ⦋(image (θ ≫ p)).len⦌) e j
    (image.fac_lift F) (face i s), ← face_comp]
  exact congrArg (Deg.mk _ _) (face_eq_of_eq hj.symm s)

/-- Every operator has a factorization into a surjection and an injection. -/
theorem exists_fac {m : SimplexCategory} {n : ℕ} (θ : m ⟶ ⦋n⦌) :
    ∃ (k : ℕ) (e : m ⟶ ⦋k⦌) (i : ⦋k⦌ ⟶ ⦋n⦌), Epi e ∧ Mono i ∧ e ≫ i = θ :=
  ⟨(image θ).len, factorThruImage θ, image.ι θ, inferInstanceAs (Epi (factorThruImage θ)),
    inferInstanceAs (Mono (image.ι θ)), image.fac θ⟩

theorem map_id {n : SimplexCategory} (x : S.Deg n) : map (𝟙 n) x = x := by
  obtain ⟨a, p, s⟩ := x
  rw [map_mk (𝟙 n) p s p (𝟙 _) (by simp), face_id]

theorem map_comp {l m n : SimplexCategory} (η : l ⟶ m) (θ : m ⟶ n) (x : S.Deg n) :
    map (η ≫ θ) x = map η (map θ x) := by
  obtain ⟨a, p, s⟩ := x
  obtain ⟨b, e, i, _, _, hi⟩ := exists_fac (θ ≫ p)
  obtain ⟨c, e', i', _, _, hi'⟩ := exists_fac (η ≫ e)
  have : Mono (i' ≫ i) := mono_comp i' i
  rw [map_mk θ p s e i hi, map_mk η e _ e' i' hi', ← face_comp,
    map_mk (η ≫ θ) p s e' (i' ≫ i)
      (by rw [← Category.assoc, hi', Category.assoc, hi, Category.assoc])]

end Deg

variable (S) in
/-- The simplicial set obtained from gluing data by adding degeneracies. -/
@[simps]
def toSSet : SSet.{u} where
  obj n := S.Deg n.unop
  map θ := ↾(Deg.map θ.unop)
  map_id n := by ext x; exact Deg.map_id x
  map_comp θ η := by ext x; exact Deg.map_comp η.unop θ.unop x

/-- The simplex of `S.toSSet` given by a surjection `p : [n] → [a]` and an `a`-simplex of `S`. -/
def mk {n : SimplexCategory} {a : ℕ} (p : n ⟶ ⦋a⦌) [Epi p] (s : S.Simplex a) :
    S.toSSet.obj (op n) := (⟨a, p, s⟩ : S.Deg n)

/-- The dimension of the underlying simplex of `S`. -/
def len {n : SimplexCategoryᵒᵖ} (x : S.toSSet.obj n) : ℕ := Deg.len x

@[simp]
theorem len_mk {n : SimplexCategory} {a : ℕ} (p : n ⟶ ⦋a⦌) [Epi p] (s : S.Simplex a) :
    len (mk p s) = a := rfl

theorem exists_mk {n : SimplexCategory} (x : S.toSSet.obj (op n)) :
    ∃ (a : ℕ) (p : n ⟶ ⦋a⦌) (_ : Epi p) (s : S.Simplex a), mk p s = x :=
  ⟨Deg.len x, Deg.p x, Deg.epi x, Deg.core x, rfl⟩

theorem mk_injective {n : SimplexCategory} {a : ℕ} (p : n ⟶ ⦋a⦌) [Epi p] :
    Function.Injective (mk (S := S) p) := fun s t h => by
  have h' : (⟨a, p, s⟩ : S.Deg n) = ⟨a, p, t⟩ := h
  injection h'

/-- The representation of a simplex as a degeneracy of a simplex of `S` is unique. -/
theorem mk_eq_mk_iff {n : SimplexCategory} {a : ℕ} {p q : n ⟶ ⦋a⦌} [Epi p] [Epi q]
    {s t : S.Simplex a} : mk p s = mk q t ↔ p = q ∧ s = t := by
  constructor
  · intro h
    have h' : (⟨a, p, s⟩ : S.Deg n) = ⟨a, q, t⟩ := h
    injection h' with _ h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The action of a simplicial operator, computed from a factorization of the composite. -/
theorem map_mk {m n : SimplexCategory} (θ : m ⟶ n) {a b : ℕ} {p : n ⟶ ⦋a⦌} [Epi p]
    {s : S.Simplex a} {e : m ⟶ ⦋b⦌} [Epi e] {i : ⦋b⦌ ⟶ ⦋a⦌} [Mono i] (h : e ≫ i = θ ≫ p) :
    S.toSSet.map θ.op (mk p s) = mk e (face i s) := Deg.map_mk θ p s e i h

/-- A simplex of the gluing data, as a simplex of the simplicial set. -/
def ofSimplex {n : ℕ} (s : S.Simplex n) : S.toSSet _⦋n⦌ := mk (𝟙 ⦋n⦌) s

theorem ofSimplex_injective {n : ℕ} : Function.Injective (ofSimplex (S := S) (n := n)) :=
  mk_injective _

/-- Every simplex is the degeneracy along `p` of its underlying simplex. -/
theorem map_op_ofSimplex {n : SimplexCategory} {a : ℕ} (p : n ⟶ ⦋a⦌) [Epi p] (s : S.Simplex a) :
    S.toSSet.map p.op (ofSimplex s) = mk p s := by
  rw [ofSimplex, map_mk p (e := p) (i := 𝟙 _) rfl, face_id]

theorem toSSet_map_ofSimplex {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (s : S.Simplex n) :
    S.toSSet.map f.op (ofSimplex s) = ofSimplex (face f s) :=
  map_mk f (by simp)

theorem mem_nonDegenerate_iff_len {n : ℕ} (x : S.toSSet _⦋n⦌) :
    x ∈ S.toSSet.nonDegenerate n ↔ len x = n := by
  obtain ⟨a, p, _, s, rfl⟩ := exists_mk x
  have ha : a ≤ n := SimplexCategory.le_of_epi p
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, len_mk]
  constructor
  · intro h
    by_contra hne
    exact h ⟨a, lt_of_le_of_ne ha hne, p, ofSimplex s, map_op_ofSimplex p s⟩
  · rintro rfl ⟨m, hm, f, y, h⟩
    obtain ⟨b, q, _, t, rfl⟩ := exists_mk y
    obtain ⟨c, e, i, _, _, hi⟩ := Deg.exists_fac (f ≫ q)
    rw [map_mk f hi] at h
    have h1 : c = a := congrArg len h
    have h2 := SimplexCategory.le_of_mono i
    have h3 : b ≤ m := SimplexCategory.le_of_epi q
    omega

theorem ofSimplex_mem_nonDegenerate {n : ℕ} (s : S.Simplex n) :
    ofSimplex s ∈ S.toSSet.nonDegenerate n :=
  (mem_nonDegenerate_iff_len _).mpr rfl

/-- The nondegenerate simplices are exactly the simplices of the gluing data. -/
theorem mem_nonDegenerate_iff {n : ℕ} (x : S.toSSet _⦋n⦌) :
    x ∈ S.toSSet.nonDegenerate n ↔ ∃ s : S.Simplex n, ofSimplex s = x := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [mem_nonDegenerate_iff_len] at h
    obtain ⟨a, p, _, s, rfl⟩ := exists_mk x
    obtain rfl : a = n := h
    exact ⟨s, mk_eq_mk_iff.mpr ⟨(SimplexCategory.eq_id_of_epi p).symm, rfl⟩⟩
  · rintro ⟨s, rfl⟩
    exact ofSimplex_mem_nonDegenerate s

/-- The bijection between the simplices of the gluing data and the nondegenerate simplices of the
simplicial set. -/
def nonDegenerateEquiv (n : ℕ) : S.Simplex n ≃ S.toSSet.nonDegenerate n :=
  Equiv.ofBijective (fun s => ⟨ofSimplex s, ofSimplex_mem_nonDegenerate s⟩)
    ⟨fun _ _ h => ofSimplex_injective (congrArg Subtype.val h), fun x =>
      let ⟨s, hs⟩ := (mem_nonDegenerate_iff x.1).mp x.2; ⟨s, Subtype.ext hs⟩⟩

@[simp]
theorem nonDegenerateEquiv_apply_coe {n : ℕ} (s : S.Simplex n) :
    (nonDegenerateEquiv n s : S.toSSet _⦋n⦌) = ofSimplex s := rfl

/-- The simplicial set of gluing data is a trisp. -/
instance : IsTrisp S.toSSet where
  map_mem_nonDegenerate f _ x hx := by
    obtain ⟨s, rfl⟩ := (mem_nonDegenerate_iff x).mp hx
    rw [toSSet_map_ofSimplex]
    exact ofSimplex_mem_nonDegenerate _

theorem vertexAt_ofSimplex {n : ℕ} (s : S.Simplex n) (i : Fin (n + 1)) :
    vertexAt (ofSimplex s) i = ofSimplex (vertex s i) :=
  toSSet_map_ofSimplex _ s

/-- Gluing data is regular exactly when its simplicial set is nonsingular. -/
theorem nonsingular_toSSet_iff : S.toSSet.Nonsingular ↔ S.IsRegular := by
  rw [nonsingular_iff_injective_vertexAt]
  constructor
  · intro h n s i j hij
    exact h n _ (ofSimplex_mem_nonDegenerate s) (by
      rw [vertexAt_ofSimplex, vertexAt_ofSimplex, hij])
  · intro h n x hx i j hij
    obtain ⟨s, rfl⟩ := (mem_nonDegenerate_iff x).mp hx
    rw [vertexAt_ofSimplex, vertexAt_ofSimplex] at hij
    exact h n s (ofSimplex_injective hij)

/-! ### Maps -/

/-- The simplicial map induced by a map of gluing data. -/
def mapSSet (φ : S ⟶ T) : S.toSSet ⟶ T.toSSet where
  app n := ↾fun x : S.Deg n.unop => mk x.p (φ.app _ x.core)
  naturality m n θ := by
    ext x
    obtain ⟨a, p, _, s, rfl⟩ := exists_mk (n := m.unop) x
    obtain ⟨b, e, i, _, _, hi⟩ := Deg.exists_fac (θ.unop ≫ p)
    refine (congrArg (fun x : S.Deg n.unop => mk (S := T) x.p (φ.app _ x.core))
      (map_mk (S := S) θ.unop (s := s) hi)).trans ?_
    refine Eq.trans ?_ (map_mk (S := T) θ.unop (s := φ.app _ s) hi).symm
    exact congrArg (mk e) (app_face φ i s)

@[simp]
theorem mapSSet_app_mk (φ : S ⟶ T) {n : SimplexCategory} {a : ℕ} (p : n ⟶ ⦋a⦌) [Epi p]
    (s : S.Simplex a) : (mapSSet φ).app (op n) (mk p s) = mk p (φ.app _ s) := rfl

@[simp]
theorem mapSSet_ofSimplex (φ : S ⟶ T) {n : ℕ} (s : S.Simplex n) :
    (mapSSet φ).app _ (ofSimplex s) = ofSimplex (φ.app _ s) := rfl

/-- The functor that sends gluing data to its simplicial set. -/
@[simps]
def toSSetFunctor : GluingData.{u} ⥤ SSet.{u} where
  obj S := S.toSSet
  map φ := mapSSet φ

/-- The semisimplicial set underlying a simplicial set. Its simplices are all simplices, also the
degenerate ones. -/
abbrev restrict (X : SSet.{u}) : GluingData.{u} := SemiSimplexCategory.toSimplexCategory.op ⋙ X

theorem face_restrict {X : SSet.{u}} {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (x : X _⦋n⦌) :
    face (S := restrict X) f x = X.map f.op x :=
  congrArg (fun g : ⦋m⦌ ⟶ ⦋n⦌ => X.map g.op x) (toSimplexCategory_map_faceHom f)

/-- The map `S.toSSet ⟶ X` given by a map of `S` to the semisimplicial set underlying `X`. -/
def desc {X : SSet.{u}} (φ : S ⟶ restrict X) : S.toSSet ⟶ X where
  app n := ↾fun x : S.Deg n.unop => X.map x.p.op (φ.app _ x.core)
  naturality m n θ := by
    ext x
    obtain ⟨a, p, _, s, rfl⟩ := exists_mk (n := m.unop) x
    obtain ⟨b, e, i, _, _, hi⟩ := Deg.exists_fac (θ.unop ≫ p)
    refine (congrArg (fun x : S.Deg n.unop => X.map x.p.op (φ.app _ x.core))
      (map_mk (S := S) θ.unop (s := s) hi)).trans ?_
    refine (congrArg (X.map e.op) ((app_face φ i s).trans (face_restrict i _))).trans ?_
    have h (y : X _⦋a⦌) : X.map e.op (X.map i.op y) = X.map θ (X.map p.op y) := by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, hi]
      rfl
    exact h _

@[simp]
theorem desc_app_mk {X : SSet.{u}} (φ : S ⟶ restrict X) {n : SimplexCategory} {a : ℕ}
    (p : n ⟶ ⦋a⦌) [Epi p] (s : S.Simplex a) :
    (desc φ).app (op n) (mk p s) = X.map p.op (φ.app (op ⦋a⦌ₛ) s) := rfl

@[simp]
theorem desc_ofSimplex {X : SSet.{u}} (φ : S ⟶ restrict X) {n : ℕ} (s : S.Simplex n) :
    (desc φ).app (op ⦋n⦌) (ofSimplex s) = φ.app (op ⦋n⦌ₛ) s :=
  CategoryTheory.Functor.map_id_apply X (op ⦋n⦌) _

/-- Two maps out of the simplicial set of gluing data agree if they agree on the simplices of the
gluing data. -/
theorem toSSet_hom_ext {X : SSet.{u}} {F G : S.toSSet ⟶ X}
    (h : ∀ (n : ℕ) (s : S.Simplex n),
      F.app (op ⦋n⦌) (ofSimplex s) = G.app (op ⦋n⦌) (ofSimplex s)) : F = G := by
  ext n x
  obtain ⟨a, p, _, s, rfl⟩ := exists_mk (n := n.unop) x
  rw [← map_op_ofSimplex p s]
  exact (NatTrans.naturality_apply F p.op _).trans
    ((congrArg _ (h a s)).trans (NatTrans.naturality_apply G p.op _).symm)

/-- The inclusion of the gluing data into the semisimplicial set underlying `S.toSSet`. -/
@[simps]
def unit (S : GluingData.{u}) : S ⟶ restrict S.toSSet where
  app n := ↾fun s : S.Simplex n.unop.len => ofSimplex s
  naturality m n f := by
    ext s
    exact (congrArg ofSimplex (map_op_eq_face f.unop s)).trans
      (toSSet_map_ofSimplex (operator f.unop) s).symm

/-- **Universal property**: maps from the simplicial set of `S` to `X` are the maps of `S` to the
semisimplicial set underlying `X`. -/
def homEquiv (S : GluingData.{u}) (X : SSet.{u}) : (S.toSSet ⟶ X) ≃ (S ⟶ restrict X) where
  toFun F := unit S ≫ Functor.whiskerLeft _ F
  invFun φ := desc φ
  left_inv F := toSSet_hom_ext fun n s => desc_ofSimplex _ s
  right_inv φ := by
    ext n s
    exact desc_ofSimplex φ (n := n.unop.len) s

theorem homEquiv_app {X : SSet.{u}} (F : S.toSSet ⟶ X) {n : ℕ} (s : S.Simplex n) :
    (homEquiv S X F).app (op ⦋n⦌ₛ) s = F.app _ (ofSimplex s) := rfl

@[simp]
theorem homEquiv_symm_apply {X : SSet.{u}} (φ : S ⟶ restrict X) :
    (homEquiv S X).symm φ = desc φ := rfl

/-- The passage from gluing data to simplicial sets is left adjoint to restriction. -/
def adjunction : toSSetFunctor.{u} ⊣
    (Functor.whiskeringLeft _ _ (Type u)).obj SemiSimplexCategory.toSimplexCategory.op :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := fun φ ψ => toSSet_hom_ext fun n s => by
        change (desc (φ ≫ ψ)).app _ (ofSimplex s) = (desc ψ).app _ (ofSimplex (φ.app _ s))
        rw [desc_ofSimplex, desc_ofSimplex]; rfl
      homEquiv_naturality_right := fun F G => rfl }

end GluingData

/-! ### The gluing data of a trisp -/

section Trisp

open GluingData

/-- The **gluing data of a trisp**: its nondegenerate simplices, with their faces. -/
def gluingData (X : SSet.{u}) [IsTrisp X] : GluingData.{u} where
  obj n := X.nonDegenerate n.unop.len
  map f := ↾fun x => ⟨X.map (operator f.unop).op x.1,
    IsTrisp.map_mem_nonDegenerate X (operator f.unop) x.2⟩
  map_id n := by
    ext x
    exact (congrArg (fun f : ⦋n.unop.len⦌ ⟶ ⦋n.unop.len⦌ => X.map f.op x.1)
      (operator_id n.unop.len)).trans (CategoryTheory.Functor.map_id_apply X _ x.1)
  map_comp {k _ n} f g := by
    ext x
    exact (congrArg (fun f : ⦋n.unop.len⦌ ⟶ ⦋k.unop.len⦌ => X.map f.op x.1)
      (operator_comp g.unop f.unop)).trans (CategoryTheory.Functor.map_comp_apply X _ _ x.1)

section

variable (X : SSet.{u}) [IsTrisp X]

/-- The inclusion of the nondegenerate simplices into all simplices. -/
def gluingDataι : gluingData X ⟶ restrict X where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl

variable {X} in
/-- The nondegenerate simplex given by a simplex of the gluing data of `X`. -/
def GluingData.val {n : ℕ} (x : (gluingData X).Simplex n) : X _⦋n⦌ :=
  (gluingDataι X).app (op ⦋n⦌ₛ) x

variable {X} in
/-- The simplex of the gluing data given by a nondegenerate simplex. -/
def GluingData.ofNonDegenerate {n : ℕ} (x : X _⦋n⦌) (hx : x ∈ X.nonDegenerate n) :
    (gluingData X).Simplex n :=
  (⟨x, hx⟩ : X.nonDegenerate n)

variable {X}

@[simp]
theorem GluingData.val_ofNonDegenerate {n : ℕ} (x : X _⦋n⦌) (hx : x ∈ X.nonDegenerate n) :
    val (ofNonDegenerate x hx) = x := rfl

theorem GluingData.val_mem_nonDegenerate {n : ℕ} (x : (gluingData X).Simplex n) :
    val x ∈ X.nonDegenerate n := Subtype.property (p := (· ∈ X.nonDegenerate n)) x

theorem GluingData.val_injective {n : ℕ} :
    Function.Injective (val (X := X) (n := n)) :=
  Subtype.val_injective (p := (· ∈ X.nonDegenerate n))

/-- The faces in the gluing data of `X` are the faces in `X`. -/
theorem GluingData.val_face {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (x : (gluingData X).Simplex n) :
    val (face f x) = X.map f.op (val x) := by
  rw [← face_restrict]
  exact app_face (gluingDataι X) f x

theorem GluingData.val_vertex {n : ℕ} (x : (gluingData X).Simplex n) (i : Fin (n + 1)) :
    val (vertex x i) = vertexAt (val x) i := val_face _ x

variable (X)

/-- The map from the simplicial set of the gluing data of `X` to `X`. -/
def gluingDataHom : (gluingData X).toSSet ⟶ X := desc (gluingDataι X)

variable {X} in
theorem gluingDataHom_app_mk {n : SimplexCategory} {a : ℕ}
    (p : n ⟶ ⦋a⦌) [Epi p] (x : (gluingData X).Simplex a) :
    (gluingDataHom X).app (op n) (mk p x) = X.map p.op (val x) := rfl

variable {X} in
@[simp]
theorem gluingDataHom_ofSimplex {n : ℕ} (x : (gluingData X).Simplex n) :
    (gluingDataHom X).app (op ⦋n⦌) (ofSimplex x) = val x := desc_ofSimplex _ x

instance : IsIso (gluingDataHom X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨n⟩⟩
  rw [isIso_iff_bijective]
  constructor
  · intro x y h
    obtain ⟨a, p, _, x, rfl⟩ := exists_mk x
    obtain ⟨b, q, _, y, rfl⟩ := exists_mk y
    rw [gluingDataHom_app_mk, gluingDataHom_app_mk] at h
    obtain rfl := X.unique_nonDegenerate_dim _ p ⟨_, val_mem_nonDegenerate x⟩ rfl q
      ⟨_, val_mem_nonDegenerate y⟩ h
    have h1 := X.unique_nonDegenerate_simplex _ p ⟨_, val_mem_nonDegenerate x⟩ rfl q
      ⟨_, val_mem_nonDegenerate y⟩ h
    obtain rfl : x = y := h1
    obtain rfl := X.unique_nonDegenerate_map _ p ⟨_, val_mem_nonDegenerate x⟩ rfl q
      ⟨_, val_mem_nonDegenerate x⟩ h
    rfl
  · intro y
    obtain ⟨a, p, _, x, rfl⟩ := X.exists_nonDegenerate y
    exact ⟨mk p (ofNonDegenerate x.1 x.2), rfl⟩

end

/-- A trisp is recovered from its gluing data. -/
def gluingDataIso (X : SSet.{u}) [IsTrisp X] : (gluingData X).toSSet ≅ X := asIso (gluingDataHom X)

/-- Gluing data is recovered from its simplicial set. -/
def gluingDataToSSetIso (S : GluingData.{u}) : S ≅ gluingData S.toSSet :=
  NatIso.ofComponents (fun n => (nonDegenerateEquiv n.unop.len).toIso) fun {m n} f => by
    ext s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((GluingData.unit S).naturality f) s

/-- The gluing data of a trisp is regular exactly when the trisp is nonsingular. -/
theorem gluingData_isRegular_iff (X : SSet.{u}) [IsTrisp X] :
    (gluingData X).IsRegular ↔ X.Nonsingular := by
  rw [← nonsingular_toSSet_iff]
  exact ⟨fun _ => .of_iso (gluingDataIso X), fun _ => .of_iso (gluingDataIso X).symm⟩

/-- A simplicial set is a trisp exactly when it arises from gluing data. -/
theorem isTrisp_iff_exists_gluingData (X : SSet.{u}) :
    IsTrisp X ↔ ∃ S : GluingData.{u}, Nonempty (S.toSSet ≅ X) :=
  ⟨fun _ => ⟨gluingData X, ⟨gluingDataIso X⟩⟩, fun ⟨_, ⟨e⟩⟩ => .of_iso e⟩

/-- A trisp, as an object of the category whose maps preserve nondegenerate simplices. -/
structure TrispCat where
  /-- The simplicial set. -/
  toSSet : SSet.{u}
  [isTrisp : IsTrisp toSSet]

attribute [instance] TrispCat.isTrisp

/-- Maps of trisps that send nondegenerate simplices to nondegenerate simplices, that is, that map
every simplex isomorphically onto a simplex. -/
@[ext]
structure TrispCat.Hom (X Y : TrispCat.{u}) where
  /-- The map of simplicial sets. -/
  hom : X.toSSet ⟶ Y.toSSet
  /-- Nondegenerate simplices are sent to nondegenerate simplices. -/
  mem_nonDegenerate : ∀ (n : ℕ) (x : X.toSSet _⦋n⦌), x ∈ X.toSSet.nonDegenerate n →
    hom.app _ x ∈ Y.toSSet.nonDegenerate n

@[simps]
instance : Category TrispCat.{u} where
  Hom := TrispCat.Hom
  id X := ⟨𝟙 _, fun _ _ hx => hx⟩
  comp f g := ⟨f.hom ≫ g.hom, fun n x hx => g.mem_nonDegenerate n _ (f.mem_nonDegenerate n x hx)⟩

@[ext]
theorem TrispCat.hom_ext {X Y : TrispCat.{u}} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  TrispCat.Hom.ext h

/-- Isomorphisms of simplicial sets are isomorphisms of trisps. -/
@[simps]
def TrispCat.isoMk {X Y : TrispCat.{u}} (e : X.toSSet ≅ Y.toSSet) : X ≅ Y where
  hom := ⟨e.hom, fun _ x hx => (SSet.nonDegenerate_iff_of_isIso e.hom x).mpr hx⟩
  inv := ⟨e.inv, fun _ x hx => (SSet.nonDegenerate_iff_of_isIso e.inv x).mpr hx⟩

/-- Gluing data as a trisp. -/
@[simps]
def toTrispCat : GluingData.{u} ⥤ TrispCat.{u} where
  obj S := ⟨S.toSSet⟩
  map φ := ⟨mapSSet φ, fun n x hx => by
    obtain ⟨s, rfl⟩ := (mem_nonDegenerate_iff x).mp hx
    exact ofSimplex_mem_nonDegenerate _⟩

/-- The gluing data of a trisp, as a functor. -/
def ofTrispCat : TrispCat.{u} ⥤ GluingData.{u} where
  obj X := gluingData X.toSSet
  map {X Y} f :=
    { app := fun n => ↾fun x : X.toSSet.nonDegenerate n.unop.len =>
        (⟨f.hom.app _ x.1, f.mem_nonDegenerate _ _ x.2⟩ : Y.toSSet.nonDegenerate n.unop.len)
      naturality := fun m n g => by
        ext x
        apply Subtype.ext
        exact NatTrans.naturality_apply f.hom (operator g.unop).op
          (val (X := X.toSSet) (n := m.unop.len) x) }

theorem val_ofTrispCat_map {X Y : TrispCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (x : (gluingData X.toSSet).Simplex n) :
    val (X := Y.toSSet) ((ofTrispCat.map f).app (op ⦋n⦌ₛ) x) = f.hom.app _ (val x) := rfl

/-- **Gluing data are equivalent to trisps**, with the simplicial maps that send nondegenerate
simplices to nondegenerate simplices. -/
def gluingDataEquivalence : GluingData.{u} ≌ TrispCat.{u} :=
  CategoryTheory.Equivalence.mk toTrispCat ofTrispCat
    (NatIso.ofComponents gluingDataToSSetIso fun φ => by ext n s; rfl)
    (NatIso.ofComponents (fun X => TrispCat.isoMk (gluingDataIso X.toSSet)) fun {X Y} f => by
      apply TrispCat.hom_ext
      refine toSSet_hom_ext fun n s => ?_
      exact ((gluingDataHom_ofSimplex (X := Y.toSSet) _).trans (val_ofTrispCat_map f s)).trans
        (congrArg _ (gluingDataHom_ofSimplex (X := X.toSSet) s).symm))

end Trisp

end TopComb
