module

public import Mathlib.Order.Fin.Tuple
public import TopComb.Trisp.Gluing

/-!
# Cones over trisps

The cone over a trisp `L`, given by gluing data, has the simplices of `L`, one further vertex, the
apex, and for every simplex of `L` the simplex spanned by it and the apex. The vertices of a simplex
of a trisp are ordered, so one has to choose the place of the apex. The choice is given by a set `B`
of vertices of `L` such that in every simplex the vertices in `B` come after the other ones
(`TopComb.GluingData.IsCut`): the apex comes before the vertices in `B` and after the other ones.
For `B = ∅` the apex is the last vertex, for `B = univ` it is the first one.

## Main definitions and statements

* `TopComb.GluingData.SimplexOn`: simplices whose vertices are numbered by an ordered set, which may
  be empty;
* `TopComb.GluingData.cone L B`: the cone, with the inclusion `coneBase` of the base;
* `TopComb.GluingData.ConeSimplex.exists_eq_base`, `ConeSimplex.exists_eq_insert` and
  `ConeSimplex.eq_coneApex`: the simplices of the cone are the simplices of the base, the simplices
  `coneInsert hB s` spanned by the apex and a simplex `s` of the base, and the apex.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 2.3.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite

open scoped Simplicial

namespace TopComb.GluingData

variable {L : GluingData.{u}}

/-! ### Simplices on ordered sets -/

/-- The face maps are compatible with compositions. -/
theorem faceEmb_trans {k m n : ℕ} (g : Fin (k + 1) ↪o Fin (m + 1)) (f : Fin (m + 1) ↪o Fin (n + 1))
    (s : L.Simplex n) : faceEmb (g.trans f) s = faceEmb g (faceEmb f s) := by
  rw [faceEmb_eq_face, faceEmb_eq_face, faceEmb_eq_face, ← face_comp]
  rfl

/-- The face map of the identity is the identity. -/
@[simp]
theorem faceEmb_refl {n : ℕ} (s : L.Simplex n) : faceEmb (.refl _) s = s := by
  rw [faceEmb_eq_face]
  exact face_id s

variable (L) in
/-- A simplex of a trisp whose vertices are numbered by an ordered set `T`, given by all its faces:
the face of an order embedding `e` of `{0, …, m}` in `T` is an `m`-simplex, and the faces are
compatible. If `T` has `n + 1` elements, this is an `n`-simplex; if `T` is empty, there is exactly
one such object, the empty simplex. -/
@[ext]
structure SimplexOn (T : Type) [LinearOrder T] : Type u where
  /-- The faces. -/
  val : ∀ m : ℕ, (Fin (m + 1) ↪o T) → L.Simplex m
  /-- The faces are compatible. -/
  val_trans : ∀ (k m : ℕ) (f : Fin (k + 1) ↪o Fin (m + 1)) (e : Fin (m + 1) ↪o T),
    val k (f.trans e) = faceEmb f (val m e)

namespace SimplexOn

variable {T T' : Type} [LinearOrder T] [LinearOrder T']

/-- The restriction of a simplex to a face. -/
def restrict (h : T' ↪o T) (s : L.SimplexOn T) : L.SimplexOn T' where
  val m e := s.val m (e.trans h)
  val_trans k m f e := s.val_trans k m f (e.trans h)

/-- The vertex with the number `i`. -/
def vertex (s : L.SimplexOn T) (i : T) : L.Simplex 0 :=
  s.val 0 (OrderEmbedding.ofStrictMono (fun _ => i) fun a b h => by omega)

/-- The vertices of a restriction. -/
@[simp]
theorem vertex_restrict (h : T' ↪o T) (s : L.SimplexOn T) (i : T') :
    (s.restrict h).vertex i = s.vertex (h i) := rfl

/-- An `n`-simplex, with all its faces. -/
def ofSimplex {n : ℕ} (s : L.Simplex n) : L.SimplexOn (Fin (n + 1)) where
  val _ e := faceEmb e s
  val_trans _ _ f e := faceEmb_trans f e s

/-- The faces of an `n`-simplex, seen as a simplex on an ordered set. -/
@[simp]
theorem ofSimplex_val {n m : ℕ} (s : L.Simplex n) (e : Fin (m + 1) ↪o Fin (n + 1)) :
    (ofSimplex s).val m e = faceEmb e s := rfl

/-- The vertices of an `n`-simplex, seen as a simplex on an ordered set. -/
theorem vertex_ofSimplex {n : ℕ} (s : L.Simplex n) (i : Fin (n + 1)) :
    (ofSimplex s).vertex i = GluingData.vertex s i := faceEmb_eq_face _ s

/-- The restriction of an `n`-simplex to a face is this face. -/
theorem restrict_ofSimplex {n m : ℕ} (s : L.Simplex n) (e : Fin (m + 1) ↪o Fin (n + 1)) :
    (ofSimplex s).restrict e = ofSimplex (faceEmb e s) :=
  SimplexOn.ext (funext fun _ => funext fun f => faceEmb_trans f e s)

/-- A simplex on the ordered set `{0, …, n}` is an `n`-simplex. -/
def equivSimplex (n : ℕ) : L.SimplexOn (Fin (n + 1)) ≃ L.Simplex n where
  toFun s := s.val n (.refl _)
  invFun := ofSimplex
  left_inv s := SimplexOn.ext (funext fun m => funext fun e => (s.val_trans m n e (.refl _)).symm)
  right_inv s := faceEmb_refl s

/-- The restriction along an isomorphism of ordered sets is bijective. -/
def congr (h : T' ≃o T) : L.SimplexOn T ≃ L.SimplexOn T' where
  toFun := restrict h.toOrderEmbedding
  invFun := restrict h.symm.toOrderEmbedding
  left_inv s := SimplexOn.ext (funext fun m => funext fun e =>
    congrArg (s.val m) (by ext i; exact h.apply_symm_apply _))
  right_inv s := SimplexOn.ext (funext fun m => funext fun e =>
    congrArg (s.val m) (by ext i; exact h.symm_apply_apply _))

/-- The vertices of a simplex whose vertices are renumbered. -/
theorem vertex_congr (h : T' ≃o T) (s : L.SimplexOn T) (i : T') :
    (congr h s).vertex i = s.vertex (h i) := rfl

/-- A simplex on a finite nonempty ordered set, as a simplex of dimension `n`. -/
def toSimplex {n : ℕ} (h : Fin (n + 1) ≃o T) (s : L.SimplexOn T) : L.Simplex n :=
  s.val n h.toOrderEmbedding

/-- The simplex `s.toSimplex h`, with the vertices numbered as before, is `s`. -/
theorem restrict_toSimplex {n : ℕ} (h : Fin (n + 1) ≃o T) (s : L.SimplexOn T) :
    (ofSimplex (s.toSimplex h)).restrict h.symm.toOrderEmbedding = s :=
  SimplexOn.ext (funext fun m => funext fun e => (s.val_trans _ _ _ _).symm.trans
    (congrArg (s.val m) (by ext i; exact h.apply_symm_apply _)))

/-- A simplex is determined by the simplex with renumbered vertices. -/
theorem toSimplex_injective {n : ℕ} (h : Fin (n + 1) ≃o T) :
    Function.Injective (toSimplex (L := L) h) := fun s t e => by
  rw [← restrict_toSimplex h s, e, restrict_toSimplex h t]

/-- Renumbering the vertices back and forth does not change a simplex. -/
theorem toSimplex_restrict_symm {n : ℕ} (h : Fin (n + 1) ≃o T) (s : L.Simplex n) :
    ((ofSimplex s).restrict h.symm.toOrderEmbedding).toSimplex h = s :=
  (congrArg (fun e : Fin (n + 1) ↪o Fin (n + 1) => faceEmb e s)
    (by ext i : 1; exact h.symm_apply_apply i)).trans (faceEmb_refl s)

/-- The empty simplex. -/
instance [IsEmpty T] : Unique (L.SimplexOn T) where
  default := ⟨fun _ e => isEmptyElim (e 0), fun _ _ _ e => isEmptyElim (e 0)⟩
  uniq _ := SimplexOn.ext (funext fun _ => funext fun e => isEmptyElim (e 0))

end SimplexOn

/-! ### The cone -/

variable (L) in
/-- A set `B` of vertices of a trisp is a **cut** if in every simplex the vertices in `B` come after
the vertices that are not in `B`. -/
def IsCut (B : Set (L.Simplex 0)) : Prop :=
  ∀ (n : ℕ) (s : L.Simplex n) (i j : Fin (n + 1)), i ≤ j → vertex s i ∈ B → vertex s j ∈ B

/-- The empty set is a cut. -/
theorem isCut_empty : L.IsCut ∅ := fun _ _ _ _ _ h => h

/-- The set of all vertices is a cut. -/
theorem isCut_univ : L.IsCut Set.univ := fun _ _ _ _ _ h => h

/-- An `n`-simplex of the cone over a trisp `L`: at most one of the vertices `0, …, n` is the apex,
and the other vertices form a simplex of `L`. The apex comes before the vertices in the set `B` and
after the other ones. -/
@[ext]
structure ConeSimplex (L : GluingData.{u}) (B : Set (L.Simplex 0)) (n : ℕ) : Type u where
  /-- The vertex with the number `i` is the apex. -/
  apex : Fin (n + 1) → Prop
  /-- There is at most one apex. -/
  eq_of_apex : ∀ i j, apex i → apex j → i = j
  /-- The face opposite to the apex. -/
  rest : L.SimplexOn {i // ¬ apex i}
  /-- The apex lies between the vertices that are not in `B` and those in `B`. -/
  lt_iff : ∀ i, apex i → ∀ j : {i // ¬ apex i}, i < j.1 ↔ rest.vertex j ∈ B

namespace ConeSimplex

variable {B : Set (L.Simplex 0)} {n m : ℕ}

/-- The faces of the simplices of a cone. -/
def restrict (f : Fin (m + 1) ↪o Fin (n + 1)) (c : ConeSimplex L B n) : ConeSimplex L B m where
  apex i := c.apex (f i)
  eq_of_apex _ _ hi hj := f.injective (c.eq_of_apex _ _ hi hj)
  rest := c.rest.restrict (OrderEmbedding.ofStrictMono (fun i : {i // ¬ c.apex (f i)} =>
    (⟨f i.1, i.2⟩ : {i // ¬ c.apex i})) fun _ _ h => f.strictMono h)
  lt_iff i hi j := f.lt_iff_lt.symm.trans (c.lt_iff (f i) hi ⟨f j.1, j.2⟩)

end ConeSimplex

variable (L) in
/-- **The cone over a trisp**. The apex is placed before the vertices in `B` and after the other
ones. For `B = ∅` the apex is the last vertex. -/
def cone (B : Set (L.Simplex 0)) : GluingData.{u} :=
  ofFaces (ConeSimplex L B) (fun f => ConeSimplex.restrict f) (fun _ _ _ => rfl) fun _ => rfl

variable {B : Set (L.Simplex 0)}

/-- The faces of the simplices of the cone are given by `ConeSimplex.restrict`. -/
theorem faceEmb_cone {m n : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1)) (c : (L.cone B).Simplex n) :
    faceEmb f c = ConeSimplex.restrict f c := rfl

variable (B) in
/-- The simplices of the base of the cone. -/
def coneBaseSimplex {n : ℕ} (s : L.Simplex n) : ConeSimplex L B n where
  apex _ := False
  eq_of_apex _ _ h := h.elim
  rest := (SimplexOn.ofSimplex s).restrict (OrderEmbedding.subtype _)
  lt_iff _ h := h.elim

variable (L B) in
/-- The inclusion of the base in the cone. -/
def coneBase : L ⟶ L.cone B where
  app n := ↾fun s : L.Simplex n.unop.len => coneBaseSimplex B s
  naturality m n f := by
    ext s
    refine ConeSimplex.ext rfl (heq_of_eq ?_)
    exact congrArg (SimplexOn.restrict (T' := {i : Fin (n.unop.len + 1) // ¬ False})
      (OrderEmbedding.subtype _)) (SimplexOn.restrict_ofSimplex (n := m.unop.len)
        (m := n.unop.len) s
      (SemiSimplexCategory.homEquiv f.unop)).symm

variable (L B) in
/-- The apex of the cone, as a simplex of dimension `0`. -/
def coneApex : ConeSimplex L B 0 where
  apex _ := True
  eq_of_apex i j _ _ := Subsingleton.elim (α := Fin 1) i j
  rest :=
    have : IsEmpty {_i : Fin 1 // ¬ True} := ⟨fun i => i.2 trivial⟩
    default
  lt_iff _ _ j := (j.2 trivial).elim

/-- For a simplex `s` of the base there is exactly one place for the apex between the vertices that
are not in `B` and the vertices in `B`. -/
theorem exists_cutPosition (hB : L.IsCut B) {n : ℕ} (s : L.Simplex n) :
    ∃ p : Fin (n + 2), ∀ i, p < p.succAbove i ↔ vertex s i ∈ B := by
  by_cases h : ∃ i, vertex s i ∈ B
  · obtain ⟨i₀, h₀, hmin⟩ := wellFounded_lt.has_min {i | vertex s i ∈ B} h
    refine ⟨i₀.castSucc, fun i => ?_⟩
    rw [Fin.lt_succAbove_iff_le_castSucc, Fin.castSucc_le_castSucc_iff]
    exact ⟨fun h' => hB n s _ _ h' h₀, fun h' => not_lt.mp (hmin i h')⟩
  · refine ⟨Fin.last _, fun i => ?_⟩
    exact ⟨fun h' => absurd h' (not_lt_of_ge (Fin.le_last _)), fun h' => (h ⟨i, h'⟩).elim⟩

/-- The place of the apex in the simplex of the cone over `s`. -/
def cutPosition (hB : L.IsCut B) {n : ℕ} (s : L.Simplex n) : Fin (n + 2) :=
  (exists_cutPosition hB s).choose

/-- The apex comes before the `i`-th vertex of `s` exactly if this vertex is in `B`. -/
theorem cutPosition_lt_iff (hB : L.IsCut B) {n : ℕ} (s : L.Simplex n) (i : Fin (n + 1)) :
    cutPosition hB s < (cutPosition hB s).succAbove i ↔ vertex s i ∈ B :=
  (exists_cutPosition hB s).choose_spec i

/-- The vertices of a simplex whose vertices are numbered by the numbers different from `p`. -/
theorem vertex_insertRest {n : ℕ} (p : Fin (n + 2)) (s : L.Simplex n) (i : Fin (n + 1)) :
    (SimplexOn.congr (finSuccAboveOrderIso p).symm (.ofSimplex s)).vertex
      (finSuccAboveOrderIso p i) = vertex s i :=
  (congrArg (SimplexOn.ofSimplex s).vertex ((finSuccAboveOrderIso p).symm_apply_apply i)).trans
    (SimplexOn.vertex_ofSimplex s i)

/-- The place of the apex is determined by the vertices in `B`. -/
theorem eq_of_lt_succAbove_iff {n : ℕ} {p q : Fin (n + 2)}
    (h : ∀ i, p < p.succAbove i ↔ q < q.succAbove i) : p = q := by
  have key : ∀ {p q : Fin (n + 2)}, (∀ i, p < p.succAbove i ↔ q < q.succAbove i) → q ≤ p := by
    intro p q h
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (hlt.trans_le (Fin.le_last q)).ne
    have h' := h i
    rw [Fin.lt_succAbove_iff_le_castSucc, Fin.lt_succAbove_iff_le_castSucc] at h'
    exact hlt.not_ge (h'.mp le_rfl)
  exact le_antisymm (key fun i => (h i).symm) (key h)

/-- The simplex of the cone that is spanned by a simplex of the base and the apex. -/
def coneInsert (hB : L.IsCut B) {n : ℕ} (s : L.Simplex n) : ConeSimplex L B (n + 1) where
  apex i := i = cutPosition hB s
  eq_of_apex _ _ hi hj := hi.trans hj.symm
  rest := SimplexOn.congr (finSuccAboveOrderIso (cutPosition hB s)).symm (.ofSimplex s)
  lt_iff := by
    rintro _ rfl j
    obtain ⟨i, rfl⟩ := (finSuccAboveOrderIso (cutPosition hB s)).surjective j
    refine (cutPosition_lt_iff hB s i).trans (Eq.to_iff (congrArg (· ∈ B) ?_))
    exact (vertex_insertRest _ s i).symm

namespace ConeSimplex

variable {n m : ℕ}

/-- The vertices of equal simplices of the cone are equal. -/
theorem rest_vertex_congr {c d : ConeSimplex L B n} (h : c = d) (i : Fin (n + 1))
    (hi : ¬ c.apex i) (hi' : ¬ d.apex i) : c.rest.vertex ⟨i, hi⟩ = d.rest.vertex ⟨i, hi'⟩ := by
  subst h
  rfl

/-- A simplex of the cone without the apex is a simplex of the base. -/
theorem exists_eq_base (c : ConeSimplex L B n) (h : ∀ i, ¬ c.apex i) :
    ∃ s : L.Simplex n, coneBaseSimplex B s = c := by
  obtain ⟨a, ha, r, hr⟩ := c
  obtain rfl : a = fun _ => False := funext fun i => propext ⟨h i, False.elim⟩
  let e : {i : Fin (n + 1) // ¬ False} ≃o Fin (n + 1) :=
    { toFun := fun i => i.1
      invFun := fun i => ⟨i, id⟩
      map_rel_iff' := Iff.rfl }
  obtain ⟨s, rfl⟩ := (SimplexOn.congr e).surjective r
  obtain ⟨s, rfl⟩ := (SimplexOn.equivSimplex n).symm.surjective s
  exact ⟨s, rfl⟩

/-- A simplex of the cone of positive dimension with the apex is spanned by the apex and a simplex
of the base. -/
theorem exists_eq_insert (hB : L.IsCut B) (c : ConeSimplex L B (n + 1)) {p : Fin (n + 2)}
    (h : c.apex p) : ∃ s : L.Simplex n, coneInsert hB s = c := by
  obtain ⟨a, ha, r, hr⟩ := c
  change a p at h
  obtain rfl : a = fun i => i = p := funext fun i => propext ⟨fun hi => ha _ _ hi h, by
    rintro rfl
    exact h⟩
  obtain ⟨s, rfl⟩ := (SimplexOn.congr (finSuccAboveOrderIso p).symm).surjective r
  obtain ⟨s, rfl⟩ := (SimplexOn.equivSimplex n).symm.surjective s
  have hp : p = cutPosition hB s := eq_of_lt_succAbove_iff fun i => by
    rw [cutPosition_lt_iff, ← vertex_insertRest p s i]
    exact hr p rfl (finSuccAboveOrderIso p i)
  subst hp
  exact ⟨s, rfl⟩

/-- The simplex of the base given by a simplex of the cone without the apex. -/
def toBase (c : ConeSimplex L B n) (h : ∀ i, ¬ c.apex i) : L.Simplex n :=
  c.rest.val n (OrderEmbedding.ofStrictMono (fun i => ⟨i, h i⟩) fun _ _ hij => hij)

/-- The simplex of the base given by `coneBaseSimplex B s` is `s`. -/
theorem toBase_coneBaseSimplex (s : L.Simplex n) : (coneBaseSimplex B s).toBase (fun _ => id) = s :=
  faceEmb_refl s

/-- Equal simplices of the cone give equal simplices of the base. -/
theorem toBase_congr {c d : ConeSimplex L B n} (h : c = d) (hc : ∀ i, ¬ c.apex i) :
    c.toBase hc = d.toBase (h ▸ hc) := by
  subst h
  rfl

/-- A face without the apex, as a simplex of the base. -/
def baseFace (c : ConeSimplex L B n) (e : Fin (m + 1) ↪o Fin (n + 1))
    (he : ∀ i, ¬ c.apex (e i)) : L.Simplex m :=
  c.rest.val m (OrderEmbedding.ofStrictMono (fun i => ⟨e i, he i⟩) fun _ _ hij => e.strictMono hij)

/-- Equal simplices of the cone have equal faces. -/
theorem baseFace_congr {c d : ConeSimplex L B n} (h : c = d) (e : Fin (m + 1) ↪o Fin (n + 1))
    (hc : ∀ i, ¬ c.apex (e i)) (hd : ∀ i, ¬ d.apex (e i)) :
    c.baseFace e hc = d.baseFace e hd := by
  subst h
  rfl

/-- A simplex of the cone is determined by the positions of the apex and by the faces without the
apex. -/
theorem ext_baseFace {c d : ConeSimplex L B n} (h : ∀ i, c.apex i ↔ d.apex i)
    (h' : ∀ (m : ℕ) (e : Fin (m + 1) ↪o Fin (n + 1)) (hc : ∀ i, ¬ c.apex (e i))
      (hd : ∀ i, ¬ d.apex (e i)), c.baseFace e hc = d.baseFace e hd) : c = d := by
  obtain ⟨a, ha, r, hr⟩ := c
  obtain ⟨a', ha', r', hr'⟩ := d
  obtain rfl : a = a' := funext fun i => propext (h i)
  obtain rfl : r = r' := SimplexOn.ext (funext fun m => funext fun e =>
    h' m (e.trans (OrderEmbedding.subtype _)) (fun i => (e i).2) fun i => (e i).2)
  rfl

/-- The face of `coneInsert hB s` opposite to the apex is `s`. -/
theorem restrict_succAbove_coneInsert (hB : L.IsCut B) (s : L.Simplex n) :
    (coneInsert hB s).restrict (Fin.succAboveOrderEmb (cutPosition hB s)) =
      coneBaseSimplex B s := by
  have h : ∀ i, ¬ ((coneInsert hB s).restrict
      (Fin.succAboveOrderEmb (cutPosition hB s))).apex i := fun i => Fin.succAbove_ne _ i
  obtain ⟨s', hs'⟩ := exists_eq_base _ h
  refine hs'.symm.trans (congrArg (coneBaseSimplex B) ?_)
  refine (toBase_coneBaseSimplex (B := B) s').symm.trans ((toBase_congr hs' _).trans ?_)
  refine (congrArg (fun e : Fin (n + 1) ↪o Fin (n + 1) => faceEmb e s) ?_).trans (faceEmb_refl s)
  ext i : 1
  exact (finSuccAboveOrderIso (cutPosition hB s)).symm_apply_apply i

/-- The apex is the only simplex of dimension `0` with the apex. -/
theorem eq_coneApex (c : ConeSimplex L B 0) {p : Fin 1} (h : c.apex p) : c = coneApex L B := by
  obtain ⟨a, ha, r, hr⟩ := c
  change a p at h
  obtain rfl : a = fun _ => True := funext fun i => propext ⟨fun _ => trivial, fun _ =>
    Subsingleton.elim p i ▸ h⟩
  have : IsEmpty {_i : Fin 1 // ¬ True} := ⟨fun i => i.2 trivial⟩
  exact ConeSimplex.ext rfl (heq_of_eq (Subsingleton.elim _ _))

/-- A simplex of the cone with the apex has the simplex that is spanned by the apex and a face
without the apex as a face. -/
theorem exists_restrict_eq_coneInsert (hB : L.IsCut B) {N : ℕ} (d : ConeSimplex L B N)
    {p : Fin (N + 1)} (hp : d.apex p) (f : Fin (n + 1) ↪o Fin (N + 1)) (s : L.Simplex n)
    (h : d.restrict f = coneBaseSimplex B s) :
    ∃ g : Fin (n + 2) ↪o Fin (N + 1), d.restrict g = coneInsert hB s ∧
      g (cutPosition hB s) = p ∧ ∀ i, g ((cutPosition hB s).succAbove i) = f i := by
  have hf : ∀ i, f i ≠ p := by
    rintro i rfl
    have h' : (d.restrict f).apex i := hp
    rw [h] at h'
    exact h'
  let T₀ : Finset (Fin (N + 1)) := Finset.univ.map f.toEmbedding
  have hT₀ : T₀.card = n + 1 := by simp [T₀]
  have hpT : p ∉ T₀ := by simpa [T₀] using hf
  have hT : (insert p T₀).card = n + 2 := by rw [Finset.card_insert_of_notMem hpT, hT₀]
  let g := (insert p T₀).orderEmbOfFin hT
  obtain ⟨q, hq⟩ : p ∈ Set.range g := by simp [g]
  have hdq : (d.restrict g).apex q := by
    change d.apex (g q)
    rwa [hq]
  obtain ⟨s', hs'⟩ := exists_eq_insert hB (d.restrict g) hdq
  have hq' : q = cutPosition hB s' := by
    rw [← hs'] at hdq
    exact hdq
  have hgf : (Fin.succAboveOrderEmb q).trans g = f := by
    rw [Finset.orderEmbOfFin_unique' hT₀ (f := f) fun i => by simp [T₀]]
    refine Finset.orderEmbOfFin_unique' hT₀ fun i => ?_
    have h' : g (q.succAbove i) ∈ insert p T₀ := Finset.orderEmbOfFin_mem ..
    exact (Finset.mem_insert.mp h').resolve_left fun h'' =>
      Fin.succAbove_ne q i (g.injective (h''.trans hq.symm))
  obtain rfl : s = s' := by
    have h' : (d.restrict g).restrict (Fin.succAboveOrderEmb q) = coneBaseSimplex B s := by
      rw [← h, ← hgf]
      rfl
    subst hq'
    rw [← hs', restrict_succAbove_coneInsert] at h'
    rw [← toBase_coneBaseSimplex (B := B) s, ← toBase_coneBaseSimplex (B := B) s']
    exact (toBase_congr h' _).symm
  subst hq'
  exact ⟨g, hs'.symm, hq, fun i => DFunLike.congr_fun hgf i⟩

end ConeSimplex

end TopComb.GluingData
