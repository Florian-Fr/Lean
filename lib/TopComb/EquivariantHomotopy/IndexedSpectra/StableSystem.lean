module

public import TopComb.EquivariantHomotopy.IndexedSpectra.RepresentationSpheres
public import TopComb.EquivariantHomotopy.StableTheory.StableGroup

/-!
# Direct limits over the complex representations of a group

Let `G` be a group. A stable system (`TopComb.StableSystem`) consists of sets `T(V)`, one for each
complex representation `V`, and maps `T(V) → T(W)` for the isomorphisms `U ⊕ V ≅ W`, which do not
depend on the isomorphism and are compatible with composition. The direct limit
(`TopComb.StableSystem.Limit`) is described as in T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, p. 140: the elements of the sets `T(V)` represent elements of the limit
(`TopComb.StableSystem.cls`), and `c ∈ T(V)`, `d ∈ T(V')` represent the same element if and only if
their images in some set `T(W)` agree (`TopComb.StableSystem.cls_eq_cls_iff`).

If the sets `T(ℂ ⊕ V)` are abelian groups and the maps between them are homomorphisms
(`TopComb.AdditiveSystem`), then the limit is an abelian group
(`TopComb.AdditiveSystem.instAddCommGroupLimit`), and `T(ℂ ⊕ V) → lim T` is a homomorphism
(`TopComb.AdditiveSystem.cls_add`).
-/

@[expose] public section

noncomputable section

universe v w w'

namespace TopComb

variable {G : Type v} [Group G]

namespace ComplexRep

variable (G) in
/-- The trivial complex line as a representation. -/
def line : ComplexRep G := ⟨TrivialLine G⟩

variable {U U' V W : ComplexRep G}

/-- The isomorphism `U ⊕ (ℂ ⊕ V) ≅ ℂ ⊕ W` of an isomorphism `U ⊕ V ≅ W`. -/
def Iso.line (e : (U.prod V).Iso W) : (U.prod ((ComplexRep.line G).prod V)).Iso
    ((ComplexRep.line G).prod W) := ⟨lineIso e.toEquiv, lineIso_smul e.map_smul⟩

/-- The isomorphism `(U' ⊕ U) ⊕ V ≅ W'` of isomorphisms `U ⊕ V ≅ W` and `U' ⊕ W ≅ W'`. -/
def Iso.sum {W' : ComplexRep G} (ψ : (U'.prod W).Iso W') (φ : (U.prod V).Iso W) :
    ((U'.prod U).prod V).Iso W' :=
  ((Iso.assoc U' U V).trans ((Iso.refl U').prod φ)).trans ψ

end ComplexRep

open ComplexRep

variable (G) in
/-- **A direct system over the complex representations**: sets `T(V)` and maps `T(V) → T(W)` for the
isomorphisms `U ⊕ V ≅ W`. -/
structure StableSystem where
  /-- The sets `T(V)`. -/
  obj : ComplexRep G → Type w
  /-- The map `T(V) → T(W)` of an isomorphism `U ⊕ V ≅ W`. -/
  map : ∀ {U V W : ComplexRep G}, (U.prod V).Iso W → obj V → obj W
  map_iso : ∀ {U U' V W : ComplexRep G}, U.Iso U' → ∀ (e : (U.prod V).Iso W)
    (e' : (U'.prod V).Iso W) (c : obj V), map e c = map e' c
  map_map : ∀ {U U' V W W' : ComplexRep G} (ψ : (U'.prod W).Iso W') (φ : (U.prod V).Iso W)
    (c : obj V), map ψ (map φ c) = map (ψ.sum φ) c

namespace StableSystem

variable (T : StableSystem.{v, w} G) {U U' V V' W : ComplexRep G}

theorem map_eq (e e' : (U.prod V).Iso W) (c : T.obj V) : T.map e c = T.map e' c :=
  T.map_iso (.refl U) e e' c

/-- The relation which defines the direct limit. -/
def Rel (c : T.obj V) (d : T.obj V') : Prop :=
  ∃ (U U' W : ComplexRep G) (e : (U.prod V).Iso W) (e' : (U'.prod V').Iso W),
    T.map e c = T.map e' d

variable {T}

theorem Rel.symm {c : T.obj V} {d : T.obj V'} : T.Rel c d → T.Rel d c :=
  fun ⟨U, U', W, e, e', h⟩ ↦ ⟨U', U, W, e', e, h.symm⟩

theorem rel_map (e : (U.prod V).Iso W) (c : T.obj V) : T.Rel c (T.map e c) :=
  ⟨W.prod U, W, _, (Iso.refl (W.prod W)).sum e, .refl (W.prod W), (T.map_map _ _ c).symm⟩

theorem Rel.refl (c : T.obj V) : T.Rel c c := ⟨V, V, _, .refl _, .refl _, rfl⟩

theorem Rel.trans {V'' : ComplexRep G} {c : T.obj V} {d : T.obj V'} {f : T.obj V''} :
    T.Rel c d → T.Rel d f → T.Rel c f := by
  rintro ⟨U, U', W, e, e', h⟩ ⟨K, K', L, k, k', h'⟩
  -- `K ⊕ W` and `U' ⊕ L` are both isomorphic to `(U' ⊕ K) ⊕ V'`.
  let ψ : (U'.prod L).Iso (K.prod W) := ((((Iso.refl U').prod k.symm).trans
    (Iso.assoc U' K V').symm).trans ((Iso.swap U' K).prod (.refl V'))).trans
      ((Iso.assoc K U' V').trans ((Iso.refl K).prod e'))
  refine ⟨_, _, K.prod W, (Iso.refl (K.prod W)).sum e, ψ.sum k', ?_⟩
  rw [← T.map_map, h, ← T.map_map, ← h', T.map_map, T.map_map]
  exact T.map_iso (.swap K U') _ _ d

variable (T)

/-- The equivalence relation which defines the direct limit. -/
def limitSetoid : Setoid (Σ M : ComplexModule G, T.obj M.toRep) where
  r p q := T.Rel p.2 q.2
  iseqv := ⟨fun p ↦ Rel.refl p.2, Rel.symm, Rel.trans⟩

/-- **The direct limit** of the sets `T(V)`. -/
def Limit : Type (max v w) := Quotient T.limitSetoid

variable {T}

/-- The class in the direct limit of an element of `T(V)`. -/
def cls (c : T.obj V) : T.Limit :=
  Quotient.mk T.limitSetoid ⟨_, T.map (exists_iso_toRep (V.prod V)).choose_spec.some c⟩

/-- **Equality in the direct limit.** -/
theorem cls_eq_cls_iff {c : T.obj V} {d : T.obj V'} : cls c = cls d ↔ T.Rel c d := by
  refine Quotient.eq.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (rel_map _ c).trans (Rel.trans h (rel_map _ d).symm)
  · exact (rel_map _ c).symm.trans (h.trans (rel_map _ d))

@[simp]
theorem cls_map (e : (U.prod V).Iso W) (c : T.obj V) : cls (T.map e c) = cls c :=
  cls_eq_cls_iff.2 (rel_map e c).symm

theorem exists_cls_eq (z : T.Limit) : ∃ (M : ComplexModule G) (c : T.obj M.toRep), cls c = z := by
  induction z using Quotient.inductionOn with
  | h p => exact ⟨p.1, p.2, Quotient.sound (rel_map _ p.2).symm⟩

/-- Each element of the direct limit is represented over a representation which contains a given
representation. -/
theorem exists_cls_eq_prod (U : ComplexRep G) (z : T.Limit) :
    ∃ (V : ComplexRep G) (c : T.obj (U.prod V)), cls c = z := by
  obtain ⟨M, c, rfl⟩ := exists_cls_eq z
  exact ⟨M.toRep, T.map (.refl _) c, cls_map _ c⟩

theorem exists_cls_eq₂ (U : ComplexRep G) (z z' : T.Limit) :
    ∃ (V : ComplexRep G) (c c' : T.obj (U.prod V)), cls c = z ∧ cls c' = z' := by
  obtain ⟨M, c, rfl⟩ := exists_cls_eq z
  obtain ⟨M', c', rfl⟩ := exists_cls_eq z'
  exact ⟨M'.toRep.prod M.toRep, T.map (Iso.assoc _ _ _) c,
    T.map ((Iso.assoc _ _ _).trans ((Iso.refl _).prod (.swap _ _))) c', cls_map _ c, cls_map _ c'⟩

theorem exists_cls_eq₃ (U : ComplexRep G) (z z' z'' : T.Limit) :
    ∃ (V : ComplexRep G) (c c' c'' : T.obj (U.prod V)),
      cls c = z ∧ cls c' = z' ∧ cls c'' = z'' := by
  obtain ⟨V, c, c', rfl, rfl⟩ := exists_cls_eq₂ U z z'
  obtain ⟨M, c'', rfl⟩ := exists_cls_eq z''
  let e : (M.toRep.prod (U.prod V)).Iso (U.prod (M.toRep.prod V)) :=
    ((Iso.assoc _ _ _).symm.trans ((Iso.swap _ _).prod (.refl _))).trans (.assoc _ _ _)
  exact ⟨M.toRep.prod V, T.map e c, T.map e c',
    T.map ((Iso.assoc _ _ _).trans ((Iso.refl _).prod (.swap _ _))) c'', cls_map _ c, cls_map _ c',
    cls_map _ c''⟩

/-- Two elements of `T(V)` which represent the same element of the direct limit have the same image
in some set `T(W)`. -/
theorem exists_map_eq {c d : T.obj V} (h : cls c = cls d) :
    ∃ (U W : ComplexRep G) (e : (U.prod V).Iso W), T.map e c = T.map e d := by
  obtain ⟨U, U', W, e, e', h⟩ := cls_eq_cls_iff.1 h
  have key : ∀ {K : ComplexRep G} (k : (K.prod V).Iso W) (f : T.obj V),
      T.map (.refl (V.prod W)) (T.map k f) = T.map (.swap W V) f := fun k f ↦
    (T.map_map _ _ f).trans (T.map_iso ((Iso.swap _ _).trans k) _ _ f)
  exact ⟨W, _, .swap W V, by rw [← key e, ← key e', h]⟩

/-- If `c` and `d` have the same image under the map of an isomorphism `U ⊕ V ≅ W`, then the same
holds for each representation `K ⊕ U` in place of `U`. -/
theorem map_eq_of_map_eq {c d : T.obj V} {e : (U.prod V).Iso W} (h : T.map e c = T.map e d)
    {K W' : ComplexRep G} (α : (K.prod U).Iso U') (e' : (U'.prod V).Iso W') :
    T.map e' c = T.map e' d := by
  let ψ : (K.prod W).Iso W' := (((Iso.refl K).prod e.symm).trans (Iso.assoc K U V).symm).trans
    ((α.prod (.refl V)).trans e')
  rw [← T.map_iso α (ψ.sum e) e' c, ← T.map_iso α (ψ.sum e) e' d, ← T.map_map, h, T.map_map]

/-- A family of maps `T(V) → B` which are compatible with the maps of the system induces a map on
the direct limit. -/
def lift {B : Type*} (f : ∀ V, T.obj V → B)
    (hf : ∀ {U V W : ComplexRep G} (e : (U.prod V).Iso W) (c : T.obj V), f W (T.map e c) = f V c) :
    T.Limit → B :=
  Quotient.lift (fun p ↦ f _ p.2) fun p q ⟨_, _, W, e, e', h⟩ ↦
    (hf e p.2).symm.trans ((congrArg (f W) h).trans (hf e' q.2))

@[simp]
theorem lift_cls {B : Type*} (f : ∀ V, T.obj V → B) (hf) (c : T.obj V) :
    lift f hf (cls c) = f V c := hf _ c

/-- **The map of direct limits** induced by a morphism of systems. -/
def limMap {T' : StableSystem.{v, w'} G} (f : ∀ V, T.obj V → T'.obj V)
    (hf : ∀ {U V W : ComplexRep G} (e : (U.prod V).Iso W) (c : T.obj V),
      f W (T.map e c) = T'.map e (f V c)) : T.Limit → T'.Limit :=
  lift (fun V c ↦ cls (f V c)) fun e c ↦ by rw [hf, cls_map]

@[simp]
theorem limMap_cls {T' : StableSystem.{v, w'} G} (f : ∀ V, T.obj V → T'.obj V) (hf) (c : T.obj V) :
    limMap f hf (cls c) = cls (f V c) := lift_cls _ _ c

end StableSystem

/-! ### The abelian group structure on the direct limit -/

variable (G) in
/-- **A system with additive structure**: the sets `T(ℂ ⊕ V)` are abelian groups, and the maps
`T(ℂ ⊕ V) → T(ℂ ⊕ W)` for `U ⊕ V ≅ W` are homomorphisms. -/
structure AdditiveSystem extends StableSystem.{v, w} G where
  /-- The group structure on `T(ℂ ⊕ V)`. -/
  group : ∀ V, AddCommGroup (obj ((line G).prod V))
  map_add : ∀ {U V W : ComplexRep G} (e : (U.prod V).Iso W) (c d : obj ((line G).prod V)),
    map e.line (c + d) = map e.line c + map e.line d

namespace AdditiveSystem

open StableSystem

attribute [instance] group

variable {T : AdditiveSystem.{v, w} G} {U V V' W : ComplexRep G}

/-- The map `T(V) → T(ℂ ⊕ V)`. -/
def toLine (c : T.obj V) : T.obj ((line G).prod V) := T.map (.refl _) c

theorem cls_toLine (c : T.obj V) : cls (toLine c) = cls c := cls_map _ c

theorem map_line_toLine (e : (U.prod V).Iso W) (c : T.obj V) :
    T.map e.line (toLine c) = toLine (T.map e c) :=
  (T.map_map _ _ c).trans ((T.map_iso (.swap _ _) _ _ c).trans (T.map_map _ _ c).symm)

theorem cls_toLine_add_map (e : (U.prod V).Iso W) (c d : T.obj V) :
    cls (toLine (T.map e c) + toLine (T.map e d)) = cls (toLine c + toLine d) := by
  rw [← map_line_toLine, ← map_line_toLine, ← T.map_add, cls_map]

theorem cls_toLine_add_congr_same {c c' d d' : T.obj V} (h : cls c = cls c') (h' : cls d = cls d') :
    cls (toLine c + toLine d) = cls (toLine c' + toLine d') := by
  obtain ⟨U, W, e, hU⟩ := exists_map_eq h
  obtain ⟨U', W', e', hU'⟩ := exists_map_eq h'
  let k : ((U'.prod U).prod V).Iso ((U'.prod U).prod V) := .refl _
  rw [← cls_toLine_add_map k c d, ← cls_toLine_add_map k c' d',
    map_eq_of_map_eq hU (.refl (U'.prod U)) k, map_eq_of_map_eq hU' (.swap U U') k]

/-- The class of the sum of two representatives depends only on their classes. -/
theorem cls_toLine_add_congr {c d : T.obj V} {c' d' : T.obj V'} (h : cls c = cls c')
    (h' : cls d = cls d') : cls (toLine c + toLine d) = cls (toLine c' + toLine d') := by
  rw [← cls_toLine_add_map (.refl (V'.prod V)) c d, ← cls_toLine_add_map (.swap V V') c' d']
  exact cls_toLine_add_congr_same (by rwa [cls_map, cls_map]) (by rwa [cls_map, cls_map])

/-- The sum of two elements of the direct limit: both are represented over a common representation
`V`, and then their images are added in the group `T(ℂ ⊕ V)`. -/
instance : Add T.Limit where
  add z z' := cls (toLine (exists_cls_eq₂ (line G) z z').choose_spec.choose +
    toLine (exists_cls_eq₂ (line G) z z').choose_spec.choose_spec.choose)

theorem cls_toLine_add (c d : T.obj V) : cls (toLine c + toLine d) = (cls c + cls d : T.Limit) := by
  have h := (exists_cls_eq₂ (line G) (cls c) (cls d)).choose_spec.choose_spec.choose_spec
  exact cls_toLine_add_congr h.1.symm h.2.symm

/-- **The map** `T(ℂ ⊕ V) → lim T` **is additive.** -/
theorem cls_add (c d : T.obj ((line G).prod V)) : cls (c + d) = (cls c + cls d : T.Limit) := by
  have h : ∀ e : T.obj ((line G).prod V), toLine e =
      T.map (Iso.line (.refl ((line G).prod V))) e := fun e ↦ T.map_eq _ _ e
  rw [← cls_toLine_add, h, h, ← T.map_add, cls_map]

theorem map_line_zero (e : (U.prod V).Iso W) :
    T.map e.line (0 : T.obj ((line G).prod V)) = 0 := by
  have h := T.map_add e 0 0
  rwa [add_zero, left_eq_add] at h

theorem cls_zero_eq : (cls (0 : T.obj ((line G).prod V)) : T.Limit) =
    cls (0 : T.obj ((line G).prod V')) := by
  rw [← cls_map (Iso.line (.refl (V'.prod V))), ← cls_map (Iso.line (.swap V V')), map_line_zero,
    map_line_zero]

instance : Zero T.Limit where
  zero := cls (0 : T.obj ((line G).prod (line G)))

theorem cls_zero : (cls (0 : T.obj ((line G).prod V)) : T.Limit) = 0 := cls_zero_eq

theorem exists_neg_add (z : T.Limit) : ∃ z' : T.Limit, z' + z = 0 := by
  obtain ⟨V, c, rfl⟩ := exists_cls_eq_prod (line G) z
  exact ⟨cls (-c), by rw [← cls_add, neg_add_cancel, cls_zero]⟩

instance : Neg T.Limit where
  neg z := (exists_neg_add z).choose

/-- **The direct limit is an abelian group.** -/
instance instAddCommGroupLimit : AddCommGroup T.Limit where
  add_assoc z z' z'' := by
    obtain ⟨V, a, b, c, rfl, rfl, rfl⟩ := exists_cls_eq₃ (line G) z z' z''
    rw [← cls_add, ← cls_add, ← cls_add, ← cls_add, add_assoc]
  zero_add z := by
    obtain ⟨V, c, rfl⟩ := exists_cls_eq_prod (line G) z
    rw [← cls_zero (V := V), ← cls_add, zero_add]
  add_zero z := by
    obtain ⟨V, c, rfl⟩ := exists_cls_eq_prod (line G) z
    rw [← cls_zero (V := V), ← cls_add, add_zero]
  add_comm z z' := by
    obtain ⟨V, a, b, rfl, rfl⟩ := exists_cls_eq₂ (line G) z z'
    rw [← cls_add, ← cls_add, add_comm]
  neg_add_cancel z := (exists_neg_add z).choose_spec
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- A map of direct limits which is given by additive maps `T(ℂ ⊕ V) → T'(ℂ ⊕ V)` is additive. -/
theorem limMap_add {T' : AdditiveSystem.{v, w'} G} (f : ∀ V, T.obj V → T'.obj V) (hf)
    (h : ∀ (V : ComplexRep G) (c d : T.obj ((line G).prod V)), f _ (c + d) = f _ c + f _ d)
    (z z' : T.Limit) :
    limMap (T := T.toStableSystem) (T' := T'.toStableSystem) f hf (z + z') =
      limMap f hf z + limMap f hf z' := by
  obtain ⟨V, a, b, rfl, rfl⟩ := exists_cls_eq₂ (line G) z z'
  rw [← cls_add, limMap_cls, limMap_cls, limMap_cls, h, cls_add]

end AdditiveSystem

end TopComb
