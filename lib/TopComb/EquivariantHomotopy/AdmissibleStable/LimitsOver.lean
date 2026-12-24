module

public import TopComb.EquivariantHomotopy.AdmissibleStable.AdmissibleClasses

/-!
# Direct limits over a class of representations

Let `T` be a direct system over the complex representations of a group `G`
(`TopComb.StableSystem`), and let `𝒜` be a class of representations (`TopComb.AdmissibleReps`). The
direct limit of the sets `T(V)`, `V ∈ 𝒜`, is `T.LimitOver 𝒜`. For `V ∈ 𝒜` an element `c ∈ T(V)`
represents the element `TopComb.StableSystem.clsOver hV c`, and two elements represent the same
element of the limit if and only if their images in some `T(W)`, `W ∈ 𝒜`, agree
(`TopComb.StableSystem.clsOver_eq_iff`).

* If the system is additive, then the limit is an abelian group
  (`TopComb.AdditiveSystem.instAddCommGroupLimitOver`).
* `TopComb.AdditiveSystem.liftHom`: homomorphisms on the limit from compatible families of maps.
* `TopComb.AdditiveSystem.Hom.lim`: morphisms of systems induce homomorphisms of the limits.
* `TopComb.AdditiveSystem.inclusion`: the homomorphism of the limits for `𝒜 ≤ ℬ`.
* `TopComb.AdditiveSystem.limitTopEquiv`: for the class of all representations the limit is
  `T.Limit`.

The map from the limit over `𝒜` to the limit over a larger class need not be injective, since
elements may become equal over a representation which does not belong to `𝒜`.
-/

@[expose] public section

noncomputable section

universe v w w' w''

namespace TopComb

open ComplexRep AdmissibleReps

variable {G : Type v} [Group G]

namespace StableSystem

variable (T : StableSystem.{v, w} G) (𝒜 : AdmissibleReps G) {U U' V V' V'' W : ComplexRep G}

/-- The relation which defines the direct limit over the class `𝒜`. -/
def RelOver (c : T.obj V) (d : T.obj V') : Prop :=
  ∃ (U U' W : ComplexRep G) (_ : W ∈ 𝒜) (e : (U.prod V).Iso W) (e' : (U'.prod V').Iso W),
    T.map e c = T.map e' d

variable {T 𝒜}

theorem RelOver.symm {c : T.obj V} {d : T.obj V'} : T.RelOver 𝒜 c d → T.RelOver 𝒜 d c :=
  fun ⟨U, U', W, hW, e, e', h⟩ ↦ ⟨U', U, W, hW, e', e, h.symm⟩

theorem relOver_map (hW : W ∈ 𝒜) (e : (U.prod V).Iso W) (c : T.obj V) :
    T.RelOver 𝒜 c (T.map e c) :=
  ⟨W.prod U, W, _, prod_mem hW hW, (Iso.refl (W.prod W)).sum e, .refl (W.prod W),
    (T.map_map _ _ c).symm⟩

theorem RelOver.refl (hV : V ∈ 𝒜) (c : T.obj V) : T.RelOver 𝒜 c c :=
  ⟨V, V, _, prod_mem hV hV, .refl _, .refl _, rfl⟩

theorem RelOver.trans {c : T.obj V} {d : T.obj V'} {f : T.obj V''} :
    T.RelOver 𝒜 c d → T.RelOver 𝒜 d f → T.RelOver 𝒜 c f := by
  rintro ⟨U, U', W, hW, e, e', h⟩ ⟨K, K', L, hL, k, k', h'⟩
  -- `K ⊕ W` and `U' ⊕ L` are both isomorphic to `(U' ⊕ K) ⊕ V'`.
  let ψ : (U'.prod L).Iso (K.prod W) := ((((Iso.refl U').prod k.symm).trans
    (Iso.assoc U' K V').symm).trans ((Iso.swap U' K).prod (.refl V'))).trans
      ((Iso.assoc K U' V').trans ((Iso.refl K).prod e'))
  refine ⟨_, _, K.prod W, prod_mem (left_mem k hL) hW, (Iso.refl (K.prod W)).sum e, ψ.sum k', ?_⟩
  rw [← T.map_map, h, ← T.map_map, ← h', T.map_map, T.map_map]
  exact T.map_iso (.swap K U') _ _ d

variable (T 𝒜)

/-- The equivalence relation which defines the direct limit over the class `𝒜`. -/
def limitOverSetoid : Setoid (Σ M : {M : ComplexModule G // M.toRep ∈ 𝒜}, T.obj M.1.toRep) where
  r p q := T.RelOver 𝒜 p.2 q.2
  iseqv := ⟨fun p ↦ RelOver.refl p.1.2 p.2, RelOver.symm, RelOver.trans⟩

/-- **The direct limit** of the sets `T(V)` over the representations `V` of the class `𝒜`. -/
def LimitOver : Type (max v w) := Quotient (T.limitOverSetoid 𝒜)

variable {T 𝒜}

/-- The class in the direct limit of an element of `T(V)`, `V ∈ 𝒜`. -/
def clsOver (hV : V ∈ 𝒜) (c : T.obj V) : T.LimitOver 𝒜 :=
  Quotient.mk (T.limitOverSetoid 𝒜) ⟨⟨_, mem_of_iso (exists_iso_toRep (V.prod V)).choose_spec.some
    (prod_mem hV hV)⟩, T.map (exists_iso_toRep (V.prod V)).choose_spec.some c⟩

/-- **Equality in the direct limit.** -/
theorem clsOver_eq_iff {hV : V ∈ 𝒜} {hV' : V' ∈ 𝒜} {c : T.obj V} {d : T.obj V'} :
    clsOver hV c = clsOver hV' d ↔ T.RelOver 𝒜 c d := by
  have key : ∀ {V : ComplexRep G} (hV : V ∈ 𝒜) (c : T.obj V), T.RelOver 𝒜 c
      (T.map (exists_iso_toRep (V.prod V)).choose_spec.some c) := fun hV c ↦
    relOver_map (mem_of_iso (exists_iso_toRep _).choose_spec.some (prod_mem hV hV)) _ c
  refine Quotient.eq.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (key hV c).trans (RelOver.trans h (key hV' d).symm)
  · exact (key hV c).symm.trans (h.trans (key hV' d))

@[simp]
theorem clsOver_map (hW : W ∈ 𝒜) (e : (U.prod V).Iso W) (c : T.obj V) :
    clsOver hW (T.map e c) = clsOver (right_mem e hW) c :=
  clsOver_eq_iff.2 (relOver_map hW e c).symm

theorem exists_clsOver_eq_complexModule (z : T.LimitOver 𝒜) :
    ∃ (M : ComplexModule G) (hM : M.toRep ∈ 𝒜) (c : T.obj M.toRep), clsOver hM c = z := by
  induction z using Quotient.inductionOn with
  | h p => exact ⟨p.1.1, p.1.2, p.2, Quotient.sound (relOver_map (mem_of_iso
      (exists_iso_toRep _).choose_spec.some (prod_mem p.1.2 p.1.2)) _ p.2).symm⟩

@[elab_as_elim]
theorem limitOver_induction {p : T.LimitOver 𝒜 → Prop}
    (h : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (c : T.obj V), p (clsOver hV c)) (z) : p z := by
  obtain ⟨M, hM, c, rfl⟩ := exists_clsOver_eq_complexModule z
  exact h _ hM c

/-- Two elements of the direct limit are represented over a common representation which contains a
given representation of the class. -/
theorem exists_clsOver_eq₂ (hU : U ∈ 𝒜) (z z' : T.LimitOver 𝒜) :
    ∃ (V : ComplexRep G) (hV : V ∈ 𝒜) (c c' : T.obj (U.prod V)),
      clsOver (prod_mem hU hV) c = z ∧ clsOver (prod_mem hU hV) c' = z' := by
  induction z using limitOver_induction with | _ M hM c
  induction z' using limitOver_induction with | _ M' hM' c'
  exact ⟨M'.prod M, prod_mem hM' hM, T.map (Iso.assoc _ _ _) c,
    T.map ((Iso.assoc _ _ _).trans ((Iso.refl _).prod (.swap _ _))) c', clsOver_map _ _ c,
    clsOver_map _ _ c'⟩

theorem exists_clsOver_eq_prod (hU : U ∈ 𝒜) (z : T.LimitOver 𝒜) :
    ∃ (V : ComplexRep G) (hV : V ∈ 𝒜) (c : T.obj (U.prod V)),
      clsOver (prod_mem hU hV) c = z := by
  obtain ⟨V, hV, c, -, h, -⟩ := exists_clsOver_eq₂ hU z z
  exact ⟨V, hV, c, h⟩

theorem exists_clsOver_eq₃ (hU : U ∈ 𝒜) (z z' z'' : T.LimitOver 𝒜) :
    ∃ (V : ComplexRep G) (hV : V ∈ 𝒜) (c c' c'' : T.obj (U.prod V)),
      clsOver (prod_mem hU hV) c = z ∧ clsOver (prod_mem hU hV) c' = z' ∧
        clsOver (prod_mem hU hV) c'' = z'' := by
  obtain ⟨V, hV, c, c', rfl, rfl⟩ := exists_clsOver_eq₂ hU z z'
  induction z'' using limitOver_induction with | _ M hM c''
  let e : (M.prod (U.prod V)).Iso (U.prod (M.prod V)) :=
    ((Iso.assoc _ _ _).symm.trans ((Iso.swap _ _).prod (.refl _))).trans (.assoc _ _ _)
  exact ⟨M.prod V, prod_mem hM hV, T.map e c, T.map e c',
    T.map ((Iso.assoc _ _ _).trans ((Iso.refl _).prod (.swap _ _))) c'', clsOver_map _ _ c,
    clsOver_map _ _ c', clsOver_map _ _ c''⟩

/-- Two elements of `T(V)` which represent the same element of the direct limit have the same image
in some set `T(W)`, `W ∈ 𝒜`. -/
theorem exists_map_eq_of_clsOver_eq {hV : V ∈ 𝒜} {c d : T.obj V}
    (h : clsOver hV c = clsOver hV d) :
    ∃ (U W : ComplexRep G) (_ : W ∈ 𝒜) (e : (U.prod V).Iso W), T.map e c = T.map e d := by
  obtain ⟨U, U', W, hW, e, e', h⟩ := clsOver_eq_iff.1 h
  have key : ∀ {K : ComplexRep G} (k : (K.prod V).Iso W) (f : T.obj V),
      T.map (.refl (V.prod W)) (T.map k f) = T.map (.swap W V) f := fun k f ↦
    (T.map_map _ _ f).trans (T.map_iso ((Iso.swap _ _).trans k) _ _ f)
  exact ⟨W, _, prod_mem hV hW, .swap W V, by rw [← key e, ← key e', h]⟩

/-- A family of maps `T(V) → B`, `V ∈ 𝒜`, which are compatible with the maps of the system induces
a map on the direct limit. -/
def liftOver {B : Type*} (f : ∀ V, V ∈ 𝒜 → T.obj V → B)
    (hf : ∀ {U V W : ComplexRep G} (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (e : (U.prod V).Iso W)
      (c : T.obj V), f W hW (T.map e c) = f V hV c) : T.LimitOver 𝒜 → B :=
  Quotient.lift (fun p ↦ f _ p.1.2 p.2) fun p q ⟨_, _, W, hW, e, e', h⟩ ↦
    (hf p.1.2 hW e p.2).symm.trans ((congrArg (f W hW) h).trans (hf q.1.2 hW e' q.2))

@[simp]
theorem liftOver_clsOver {B : Type*} (f : ∀ V, V ∈ 𝒜 → T.obj V → B) (hf) (hV : V ∈ 𝒜)
    (c : T.obj V) : liftOver f hf (clsOver hV c) = f V hV c := hf hV _ _ c

/-- **A morphism of systems**: maps `T(V) → T'(V)` which are compatible with the maps of the
systems. -/
structure Hom (T : StableSystem.{v, w} G) (T' : StableSystem.{v, w'} G) where
  /-- The maps `T(V) → T'(V)`. -/
  app : ∀ V, T.obj V → T'.obj V
  app_map : ∀ {U V W : ComplexRep G} (e : (U.prod V).Iso W) (c : T.obj V),
    app W (T.map e c) = T'.map e (app V c)

/-- **The map of direct limits** induced by a morphism of systems. -/
def Hom.limMap {T' : StableSystem.{v, w'} G} (f : Hom T T') (𝒜 : AdmissibleReps G) :
    T.LimitOver 𝒜 → T'.LimitOver 𝒜 :=
  liftOver (fun V hV c ↦ clsOver hV (f.app V c)) fun hV hW e c ↦ by rw [f.app_map, clsOver_map]

@[simp]
theorem Hom.limMap_clsOver {T' : StableSystem.{v, w'} G} (f : Hom T T') (hV : V ∈ 𝒜)
    (c : T.obj V) : f.limMap 𝒜 (clsOver hV c) = clsOver hV (f.app V c) :=
  liftOver_clsOver _ _ hV c

/-- **Exactness of direct limits.** If `β ∘ α` is constant on the limit and if for each `d ∈ T'(V)`
such that `β(d)` represents `z` some image of `d` belongs to the image of `α`, then an element of
the limit which is sent to `z` belongs to the image of `α`. -/
theorem Hom.exists_limMap_eq {T' : StableSystem.{v, w'} G} {T'' : StableSystem.{v, w''} G}
    (α : Hom T T') (β : Hom T' T'') (z : T''.LimitOver 𝒜)
    (h : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (d : T'.obj V), clsOver hV (β.app V d) = z →
      ∃ (U W : ComplexRep G) (_ : W ∈ 𝒜) (e : (U.prod V).Iso W) (c : T.obj W),
        α.app W c = T'.map e d)
    {y : T'.LimitOver 𝒜} (hy : β.limMap 𝒜 y = z) : ∃ x, α.limMap 𝒜 x = y := by
  induction y using limitOver_induction with | _ V hV d
  obtain ⟨U, W, hW, e, c, hc⟩ := h V hV d ((β.limMap_clsOver hV d).symm.trans hy)
  exact ⟨clsOver hW c, by rw [α.limMap_clsOver, hc, clsOver_map]⟩

end StableSystem

/-! ### The abelian group structure on the direct limit -/

namespace AdditiveSystem

open StableSystem

variable {T : AdditiveSystem.{v, w} G} {𝒜 ℬ : AdmissibleReps G} {U V V' W : ComplexRep G}

theorem clsOver_toLine (hV : V ∈ 𝒜) (c : T.obj V) :
    clsOver (line_prod_mem hV) (toLine c) = clsOver hV c := clsOver_map _ _ c

theorem clsOver_toLine_add_map (hW : W ∈ 𝒜) (e : (U.prod V).Iso W) (c d : T.obj V) :
    clsOver (line_prod_mem hW) (toLine (T.map e c) + toLine (T.map e d)) =
      clsOver (line_prod_mem (right_mem e hW)) (toLine c + toLine d) := by
  rw [← map_line_toLine, ← map_line_toLine, ← T.map_add, clsOver_map]

theorem clsOver_toLine_add_congr_same {hV : V ∈ 𝒜} {c c' d d' : T.obj V}
    (h : clsOver hV c = clsOver hV c') (h' : clsOver hV d = clsOver hV d') :
    clsOver (line_prod_mem hV) (toLine c + toLine d) =
      clsOver (line_prod_mem hV) (toLine c' + toLine d') := by
  obtain ⟨U, W, hW, e, hU⟩ := exists_map_eq_of_clsOver_eq h
  obtain ⟨U', W', hW', e', hU'⟩ := exists_map_eq_of_clsOver_eq h'
  have hk : (U'.prod U).prod V ∈ 𝒜 := prod_mem (prod_mem (left_mem e' hW') (left_mem e hW)) hV
  let k : ((U'.prod U).prod V).Iso ((U'.prod U).prod V) := .refl _
  rw [← clsOver_toLine_add_map hk k c d, ← clsOver_toLine_add_map hk k c' d',
    map_eq_of_map_eq hU (.refl (U'.prod U)) k, map_eq_of_map_eq hU' (.swap U U') k]

/-- The class of the sum of two representatives depends only on their classes. -/
theorem clsOver_toLine_add_congr {hV : V ∈ 𝒜} {hV' : V' ∈ 𝒜} {c d : T.obj V} {c' d' : T.obj V'}
    (h : clsOver hV c = clsOver hV' c') (h' : clsOver hV d = clsOver hV' d') :
    clsOver (line_prod_mem hV) (toLine c + toLine d) =
      clsOver (line_prod_mem hV') (toLine c' + toLine d') := by
  have hW : V'.prod V ∈ 𝒜 := prod_mem hV' hV
  rw [← clsOver_toLine_add_map hW (.refl (V'.prod V)) c d,
    ← clsOver_toLine_add_map hW (.swap V V') c' d']
  exact clsOver_toLine_add_congr_same (by rwa [clsOver_map, clsOver_map])
    (by rwa [clsOver_map, clsOver_map])

theorem exists_common_clsOver (z z' : T.LimitOver 𝒜) :
    ∃ (V : ComplexRep G) (hV : V ∈ 𝒜) (c c' : T.obj V), clsOver hV c = z ∧ clsOver hV c' = z' := by
  obtain ⟨V, hV, c, c', h, h'⟩ := exists_clsOver_eq₂ line_mem z z'
  exact ⟨_, _, c, c', h, h'⟩

/-- The sum of two elements of the direct limit: both are represented over a common representation
`V ∈ 𝒜`, and then their images are added in the group `T(ℂ ⊕ V)`. -/
instance : Add (T.LimitOver 𝒜) where
  add z z' := clsOver (line_prod_mem (exists_common_clsOver z z').choose_spec.choose)
    (toLine (exists_common_clsOver z z').choose_spec.choose_spec.choose +
      toLine (exists_common_clsOver z z').choose_spec.choose_spec.choose_spec.choose)

theorem clsOver_toLine_add_eq (hV : V ∈ 𝒜) (c d : T.obj V) :
    clsOver (line_prod_mem hV) (toLine c + toLine d) =
      (clsOver hV c + clsOver hV d : T.LimitOver 𝒜) := by
  have h := (exists_common_clsOver (clsOver hV c)
    (clsOver hV d)).choose_spec.choose_spec.choose_spec.choose_spec
  exact clsOver_toLine_add_congr h.1.symm h.2.symm

/-- **The map** `T(ℂ ⊕ V) → lim T` **is additive.** -/
theorem clsOver_add (hV : (line G).prod V ∈ 𝒜) (c d : T.obj ((line G).prod V)) :
    clsOver hV (c + d) = (clsOver hV c + clsOver hV d : T.LimitOver 𝒜) := by
  have h : ∀ e : T.obj ((line G).prod V), toLine e =
      T.map (Iso.line (.refl ((line G).prod V))) e := fun e ↦ T.map_eq _ _ e
  rw [← clsOver_toLine_add_eq, h, h, ← T.map_add, clsOver_map]

theorem clsOver_zero_eq (hV : (line G).prod V ∈ 𝒜) (hV' : (line G).prod V' ∈ 𝒜) :
    (clsOver hV (0 : T.obj ((line G).prod V)) : T.LimitOver 𝒜) =
      clsOver hV' (0 : T.obj ((line G).prod V')) := by
  have hW : (line G).prod (V'.prod V) ∈ 𝒜 :=
    line_prod_mem (prod_mem (right_mem (.refl _) hV') (right_mem (.refl _) hV))
  rw [← clsOver_map hW (Iso.line (.refl (V'.prod V))), ← clsOver_map hW (Iso.line (.swap V V')),
    map_line_zero, map_line_zero]

instance : Zero (T.LimitOver 𝒜) where
  zero := clsOver (line_prod_mem line_mem) (0 : T.obj ((line G).prod (line G)))

theorem clsOver_zero (hV : (line G).prod V ∈ 𝒜) :
    (clsOver hV (0 : T.obj ((line G).prod V)) : T.LimitOver 𝒜) = 0 := clsOver_zero_eq _ _

theorem exists_neg_add_over (z : T.LimitOver 𝒜) : ∃ z' : T.LimitOver 𝒜, z' + z = 0 := by
  obtain ⟨V, hV, c, rfl⟩ := exists_clsOver_eq_prod line_mem z
  exact ⟨clsOver _ (-c), by rw [← clsOver_add, neg_add_cancel, clsOver_zero]⟩

instance : Neg (T.LimitOver 𝒜) where
  neg z := (exists_neg_add_over z).choose

/-- **The direct limit over a class of representations is an abelian group.** -/
instance instAddCommGroupLimitOver : AddCommGroup (T.LimitOver 𝒜) where
  add_assoc z z' z'' := by
    obtain ⟨V, hV, a, b, c, rfl, rfl, rfl⟩ := exists_clsOver_eq₃ line_mem z z' z''
    rw [← clsOver_add, ← clsOver_add, ← clsOver_add, ← clsOver_add, add_assoc]
  zero_add z := by
    obtain ⟨V, hV, c, rfl⟩ := exists_clsOver_eq_prod line_mem z
    rw [← clsOver_zero (line_prod_mem hV), ← clsOver_add, zero_add]
  add_zero z := by
    obtain ⟨V, hV, c, rfl⟩ := exists_clsOver_eq_prod line_mem z
    rw [← clsOver_zero (line_prod_mem hV), ← clsOver_add, add_zero]
  add_comm z z' := by
    obtain ⟨V, hV, a, b, rfl, rfl⟩ := exists_clsOver_eq₂ line_mem z z'
    rw [← clsOver_add, ← clsOver_add, add_comm]
  neg_add_cancel z := (exists_neg_add_over z).choose_spec
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- **Homomorphisms on the direct limit**: a family of maps `T(V) → B`, `V ∈ 𝒜`, into an abelian
group `B` which is compatible with the maps of the system and additive on the groups `T(ℂ ⊕ V)`. -/
def liftHom {B : Type*} [AddCommGroup B] (f : ∀ V, V ∈ 𝒜 → T.obj V → B)
    (hf : ∀ {U V W : ComplexRep G} (hV : V ∈ 𝒜) (hW : W ∈ 𝒜) (e : (U.prod V).Iso W)
      (c : T.obj V), f W hW (T.map e c) = f V hV c)
    (hadd : ∀ (V : ComplexRep G) (hV : (line G).prod V ∈ 𝒜) (c d : T.obj ((line G).prod V)),
      f _ hV (c + d) = f _ hV c + f _ hV d) : T.LimitOver 𝒜 →+ B :=
  AddMonoidHom.mk' (liftOver (T := T.toStableSystem) f hf) fun z z' ↦ by
    obtain ⟨V, hV, a, b, rfl, rfl⟩ := exists_clsOver_eq₂ line_mem z z'
    rw [← clsOver_add, liftOver_clsOver, liftOver_clsOver, liftOver_clsOver, hadd]

@[simp]
theorem liftHom_clsOver {B : Type*} [AddCommGroup B] (f : ∀ V, V ∈ 𝒜 → T.obj V → B) (hf) (hadd)
    (hV : V ∈ 𝒜) (c : T.obj V) :
    (liftHom f hf hadd : T.LimitOver 𝒜 →+ B) (clsOver hV c) = f V hV c :=
  liftOver_clsOver (T := T.toStableSystem) f hf hV c

/-- Homomorphisms on the direct limit agree if they agree on the elements of the sets `T(V)`. -/
theorem limitOver_hom_ext {B : Type*} [AddCommGroup B] {f g : T.LimitOver 𝒜 →+ B}
    (h : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (c : T.obj V), f (clsOver hV c) = g (clsOver hV c)) :
    f = g := AddMonoidHom.ext fun z ↦ limitOver_induction h z

/-- **A morphism of additive systems.** -/
structure Hom (T : AdditiveSystem.{v, w} G) (T' : AdditiveSystem.{v, w'} G) extends
    StableSystem.Hom T.toStableSystem T'.toStableSystem where
  app_add : ∀ (V : ComplexRep G) (c d : T.obj ((line G).prod V)),
    app _ (c + d) = app _ c + app _ d

namespace Hom

variable {T' : AdditiveSystem.{v, w'} G} {T'' : AdditiveSystem.{v, w''} G}

/-- The identity. -/
protected def id (T : AdditiveSystem.{v, w} G) : Hom T T := ⟨⟨fun _ c ↦ c, fun _ _ ↦ rfl⟩,
  fun _ _ _ ↦ rfl⟩

/-- The composite of two morphisms. -/
def comp (g : Hom T' T'') (f : Hom T T') : Hom T T'' :=
  ⟨⟨fun V c ↦ g.app V (f.app V c), fun e c ↦ by rw [f.app_map, g.app_map]⟩,
    fun V c d ↦ (congrArg (g.app _) (f.app_add V c d)).trans (g.app_add V _ _)⟩

/-- **The homomorphism of direct limits** induced by a morphism of additive systems. -/
def lim (f : Hom T T') (𝒜 : AdmissibleReps G) : T.LimitOver 𝒜 →+ T'.LimitOver 𝒜 :=
  liftHom (fun V hV c ↦ clsOver hV (f.app V c)) (fun hV hW e c ↦ by rw [f.app_map, clsOver_map])
    fun V hV c d ↦ by rw [f.app_add, clsOver_add]

@[simp]
theorem lim_clsOver (f : Hom T T') (hV : V ∈ 𝒜) (c : T.obj V) :
    f.lim 𝒜 (clsOver hV c) = clsOver hV (f.app V c) := liftHom_clsOver _ _ _ hV c

theorem lim_congr {f g : Hom T T'} (h : ∀ V c, f.app V c = g.app V c) : f.lim 𝒜 = g.lim 𝒜 :=
  limitOver_hom_ext fun V hV c ↦ by rw [lim_clsOver, lim_clsOver, h]

theorem lim_id : (Hom.id T).lim 𝒜 = AddMonoidHom.id _ :=
  limitOver_hom_ext fun _ hV c ↦ lim_clsOver _ hV c

theorem lim_comp (g : Hom T' T'') (f : Hom T T') :
    (g.comp f).lim 𝒜 = (g.lim 𝒜).comp (f.lim 𝒜) :=
  limitOver_hom_ext fun V hV c ↦ by
    rw [AddMonoidHom.comp_apply, lim_clsOver, lim_clsOver, lim_clsOver]
    rfl

/-- **Exactness of direct limits**: let `α : T → T'` and `β : T' → T''` be morphisms such that
`β ∘ α` is zero on the limits, and suppose that an element `d ∈ T'(V)` for which `β(d)` represents
`0` has an image in some `T'(W)`, `W ∈ 𝒜`, which belongs to the image of `α`. Then the sequence of
the limits is exact. -/
theorem exact_lim (α : Hom T T') (β : Hom T' T'')
    (h0 : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (c : T.obj V),
      (clsOver hV (β.app V (α.app V c)) : T''.LimitOver 𝒜) = 0)
    (h : ∀ (V : ComplexRep G) (hV : V ∈ 𝒜) (d : T'.obj V),
      (clsOver hV (β.app V d) : T''.LimitOver 𝒜) = 0 →
      ∃ (U W : ComplexRep G) (_ : W ∈ 𝒜) (e : (U.prod V).Iso W) (c : T.obj W),
        α.app W c = T'.map e d) :
    Function.Exact (α.lim 𝒜) (β.lim 𝒜) := by
  refine fun y ↦ ⟨fun hy ↦ StableSystem.Hom.exists_limMap_eq α.toHom β.toHom 0 h hy, ?_⟩
  rintro ⟨x, rfl⟩
  induction x using limitOver_induction with | _ V hV c
  rw [lim_clsOver, lim_clsOver, h0]

end Hom

/-- **An isomorphism of additive systems** given by a bijective morphism. -/
theorem Hom.bijective_lim {T' : AdditiveSystem.{v, w'} G} (f : Hom T T')
    (h : ∀ V ∈ 𝒜, Function.Bijective (f.app V)) : Function.Bijective (f.lim 𝒜) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨V, hV, c, rfl⟩ := exists_clsOver_eq_prod line_mem z
    have h0 : ∀ V, f.app _ (0 : T.obj ((line G).prod V)) = 0 := fun V ↦ by
      have h1 := f.app_add V 0 0
      rwa [add_zero, left_eq_add] at h1
    rw [lim_clsOver, ← clsOver_zero (line_prod_mem hV), ← h0] at hz
    obtain ⟨U, W, hW, e, he⟩ := exists_map_eq_of_clsOver_eq hz
    rw [← f.app_map, ← f.app_map] at he
    rw [← clsOver_map hW e, (h W hW).1 he, clsOver_map, clsOver_zero]
  · induction z using limitOver_induction with | _ V hV c
    obtain ⟨c, rfl⟩ := (h V hV).2 c
    exact ⟨clsOver hV c, lim_clsOver _ _ _⟩

/-! ### Change of the class -/

variable (T) in
/-- **The homomorphism of direct limits** for classes `𝒜 ≤ ℬ`. -/
def inclusion (h : 𝒜 ≤ ℬ) : T.LimitOver 𝒜 →+ T.LimitOver ℬ :=
  liftHom (fun _ hV c ↦ clsOver (h hV) c) (fun _ hW e c ↦ clsOver_map (h hW) e c)
    fun _ hV c d ↦ clsOver_add (h hV) c d

@[simp]
theorem inclusion_clsOver (h : 𝒜 ≤ ℬ) (hV : V ∈ 𝒜) (c : T.obj V) :
    T.inclusion h (clsOver hV c) = clsOver (h hV) c := liftHom_clsOver _ _ _ hV c

theorem inclusion_refl : T.inclusion (le_refl 𝒜) = AddMonoidHom.id _ :=
  limitOver_hom_ext fun _ hV c ↦ inclusion_clsOver _ hV c

theorem inclusion_inclusion {𝒞 : AdmissibleReps G} (h : 𝒜 ≤ ℬ) (h' : ℬ ≤ 𝒞)
    (z : T.LimitOver 𝒜) : T.inclusion h' (T.inclusion h z) = T.inclusion (h.trans h') z := by
  induction z using limitOver_induction with | _ V hV c
  rw [inclusion_clsOver, inclusion_clsOver, inclusion_clsOver]

theorem inclusion_lim {T' : AdditiveSystem.{v, w'} G} (f : Hom T T') (h : 𝒜 ≤ ℬ)
    (z : T.LimitOver 𝒜) : T'.inclusion h (f.lim 𝒜 z) = f.lim ℬ (T.inclusion h z) := by
  induction z using limitOver_induction with | _ V hV c
  rw [inclusion_clsOver, Hom.lim_clsOver, Hom.lim_clsOver, inclusion_clsOver]

/-- **For the class of all representations the direct limit is `T.Limit`.** -/
def limitTopEquiv (T : AdditiveSystem.{v, w} G) : T.LimitOver ⊤ ≃+ T.Limit :=
  let f : T.LimitOver ⊤ →+ T.Limit := liftHom (fun _ _ c ↦ cls c) (fun _ _ e c ↦ cls_map e c)
    fun _ _ c d ↦ cls_add c d
  have hf : ∀ {V : ComplexRep G} (hV : V ∈ (⊤ : AdmissibleReps G)) (c : T.obj V),
      f (clsOver hV c) = cls c := fun hV c ↦ liftHom_clsOver _ _ _ hV c
  { f with
    invFun := StableSystem.lift (fun V c ↦ clsOver (mem_top V) c)
      fun e c ↦ clsOver_map (mem_top _) e c
    left_inv := fun z ↦ by
      induction z using limitOver_induction with | _ V hV c
      exact (congrArg _ (hf hV c)).trans (lift_cls _ _ c)
    right_inv := fun z ↦ by
      obtain ⟨M, c, rfl⟩ := exists_cls_eq z
      exact (congrArg f (lift_cls _ _ c)).trans (hf _ c) }

@[simp]
theorem limitTopEquiv_clsOver (hV : V ∈ (⊤ : AdmissibleReps G)) (c : T.obj V) :
    T.limitTopEquiv (clsOver hV c) = cls c :=
  liftHom_clsOver (𝒜 := ⊤) (fun _ _ c ↦ cls c) (fun _ _ e c ↦ cls_map e c)
    (fun _ _ c d ↦ cls_add c d) hV c

@[simp]
theorem limitTopEquiv_symm_cls (c : T.obj V) :
    T.limitTopEquiv.symm (cls c) = clsOver (mem_top V) c :=
  T.limitTopEquiv.symm_apply_eq.2 (limitTopEquiv_clsOver _ c).symm

end AdditiveSystem

end TopComb
