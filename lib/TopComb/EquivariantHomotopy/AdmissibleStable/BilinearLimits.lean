module

public import TopComb.EquivariantHomotopy.AdmissibleStable.LimitsOver

/-!
# Pairings of direct limits over a class of representations

Let `T`, `T'` and `T''` be additive systems over the complex representations of a group `G`
(`TopComb.AdditiveSystem`). A pairing (`TopComb.AdditiveSystem.Pairing`) consists of maps
`T(V) × T'(V) → T''(V)` which are compatible with the maps of the systems. It induces a map of the
direct limits over a class `𝒜` of representations, `TopComb.AdditiveSystem.Pairing.lim`, which is
biadditive. The elements of `T(V)` and `T'(V')` for different representations are compared over
`V' ⊕ V`.

The additivity of the maps `T(ℂ ⊕ V) × T'(ℂ ⊕ V) → T''(ℂ ⊕ V)` in one variable is only required if
the other variable is the image of an element for the representation `V`; for the composition of
maps of suspensions this restriction is necessary.
-/

@[expose] public section

noncomputable section

universe v w w' w''

namespace TopComb

open ComplexRep AdmissibleReps StableSystem

namespace AdditiveSystem

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G} {U V V' W : ComplexRep G}

/-- **A pairing of additive systems**: maps `T(V) × T'(V) → T''(V)` which are compatible with the
maps of the systems and additive in each variable, if the other variable comes from `V`. -/
structure Pairing (T : AdditiveSystem.{v, w} G) (T' : AdditiveSystem.{v, w'} G)
    (T'' : AdditiveSystem.{v, w''} G) where
  /-- The map `T(V) × T'(V) → T''(V)`. -/
  app : ∀ V, T.obj V → T'.obj V → T''.obj V
  app_map : ∀ {U V W : ComplexRep G} (e : (U.prod V).Iso W) (c : T.obj V) (d : T'.obj V),
    app W (T.map e c) (T'.map e d) = T''.map e (app V c d)
  app_add_left : ∀ (V : ComplexRep G) (c c' : T.obj ((line G).prod V)) (d : T'.obj V),
    app _ (c + c') (toLine d) = app _ c (toLine d) + app _ c' (toLine d)
  app_add_right : ∀ (V : ComplexRep G) (c : T.obj V) (d d' : T'.obj ((line G).prod V)),
    app _ (toLine c) (d + d') = app _ (toLine c) d + app _ (toLine c) d'

namespace Pairing

variable {T : AdditiveSystem.{v, w} G} {T' : AdditiveSystem.{v, w'} G}
  {T'' : AdditiveSystem.{v, w''} G} (P : Pairing T T' T'')

theorem clsOver_app_congr_same {hV : V ∈ 𝒜} {c c' : T.obj V} {d d' : T'.obj V}
    (h : clsOver hV c = clsOver hV c') (h' : clsOver hV d = clsOver hV d') :
    clsOver hV (P.app V c d) = clsOver hV (P.app V c' d') := by
  obtain ⟨U, W, hW, e, hU⟩ := exists_map_eq_of_clsOver_eq h
  obtain ⟨U', W', hW', e', hU'⟩ := exists_map_eq_of_clsOver_eq h'
  exact ((clsOver_map hW e _).symm.trans (by rw [← P.app_map, hU, P.app_map, clsOver_map])).trans
    ((clsOver_map hW' e' _).symm.trans (by rw [← P.app_map, hU', P.app_map, clsOver_map]))

/-- The class of the value of a pairing depends only on the classes. -/
theorem clsOver_app_congr {hV : V ∈ 𝒜} {hV' : V' ∈ 𝒜} {c : T.obj V} {d : T'.obj V}
    {c' : T.obj V'} {d' : T'.obj V'} (h : clsOver hV c = clsOver hV' c')
    (h' : clsOver hV d = clsOver hV' d') :
    clsOver hV (P.app V c d) = clsOver hV' (P.app V' c' d') := by
  have hW : V'.prod V ∈ 𝒜 := prod_mem hV' hV
  rw [← clsOver_map hW (.refl (V'.prod V)) (P.app V c d), ← clsOver_map hW (.swap V V')
    (P.app V' c' d'), ← P.app_map, ← P.app_map]
  exact P.clsOver_app_congr_same (by rwa [clsOver_map, clsOver_map])
    (by rwa [clsOver_map, clsOver_map])

/-- Two elements of different limits are represented over a common representation. -/
theorem exists_common_pair (z : T.LimitOver 𝒜) (z' : T'.LimitOver 𝒜) :
    ∃ (V : ComplexRep G) (hV : V ∈ 𝒜) (c : T.obj V) (d : T'.obj V),
      clsOver hV c = z ∧ clsOver hV d = z' := by
  induction z using limitOver_induction with | _ V hV c
  induction z' using limitOver_induction with | _ V' hV' d
  exact ⟨V'.prod V, prod_mem hV' hV, T.map (.refl _) c, T'.map (.swap _ _) d, clsOver_map _ _ c,
    clsOver_map _ _ d⟩

/-- The map of limits induced by a pairing. -/
def limFun (z : T.LimitOver 𝒜) (z' : T'.LimitOver 𝒜) : T''.LimitOver 𝒜 :=
  clsOver (exists_common_pair z z').choose_spec.choose
    (P.app _ (exists_common_pair z z').choose_spec.choose_spec.choose
      (exists_common_pair z z').choose_spec.choose_spec.choose_spec.choose)

theorem limFun_clsOver (hV : V ∈ 𝒜) (c : T.obj V) (d : T'.obj V) :
    P.limFun (clsOver hV c) (clsOver hV d) = clsOver hV (P.app V c d) := by
  have h := (exists_common_pair (clsOver hV c)
    (clsOver hV d)).choose_spec.choose_spec.choose_spec.choose_spec
  exact P.clsOver_app_congr h.1 h.2

theorem limFun_add_left (z z' : T.LimitOver 𝒜) (y : T'.LimitOver 𝒜) :
    P.limFun (z + z') y = P.limFun z y + P.limFun z' y := by
  obtain ⟨V, hV, a, b, rfl, rfl⟩ := exists_clsOver_eq₂ line_mem z z'
  induction y using limitOver_induction with | _ V' hV' d
  have hW : V'.prod V ∈ 𝒜 := prod_mem hV' hV
  let e : (V'.prod V).Iso (V'.prod V) := .refl _
  have h : ∀ a : T.obj ((line G).prod V), clsOver (line_prod_mem hW) (T.map e.line a) =
      clsOver (line_prod_mem hV) a := fun a ↦ clsOver_map _ _ a
  have h' : clsOver (line_prod_mem hW) (toLine (T'.map (.swap V V') d)) = clsOver hV' d :=
    (clsOver_toLine hW _).trans (clsOver_map _ _ d)
  rw [← clsOver_add, ← h, ← h, ← h, ← h', T.map_add, limFun_clsOver, limFun_clsOver,
    limFun_clsOver, P.app_add_left, clsOver_add]

theorem limFun_add_right (z : T.LimitOver 𝒜) (y y' : T'.LimitOver 𝒜) :
    P.limFun z (y + y') = P.limFun z y + P.limFun z y' := by
  obtain ⟨V, hV, a, b, rfl, rfl⟩ := exists_clsOver_eq₂ line_mem y y'
  induction z using limitOver_induction with | _ V' hV' d
  have hW : V'.prod V ∈ 𝒜 := prod_mem hV' hV
  let e : (V'.prod V).Iso (V'.prod V) := .refl _
  have h : ∀ a : T'.obj ((line G).prod V), clsOver (line_prod_mem hW) (T'.map e.line a) =
      clsOver (line_prod_mem hV) a := fun a ↦ clsOver_map _ _ a
  have h' : clsOver (line_prod_mem hW) (toLine (T.map (.swap V V') d)) = clsOver hV' d :=
    (clsOver_toLine hW _).trans (clsOver_map _ _ d)
  rw [← clsOver_add, ← h, ← h, ← h, ← h', T'.map_add, limFun_clsOver, limFun_clsOver,
    limFun_clsOver, P.app_add_right, clsOver_add]

variable (𝒜) in
/-- **The biadditive map of direct limits** induced by a pairing of additive systems. -/
def lim : T.LimitOver 𝒜 →+ T'.LimitOver 𝒜 →+ T''.LimitOver 𝒜 :=
  AddMonoidHom.mk' (fun z ↦ AddMonoidHom.mk' (P.limFun z) (P.limFun_add_right z))
    fun z z' ↦ AddMonoidHom.ext (P.limFun_add_left z z')

/-- For representatives over the same representation the pairing of the limits is given by the
pairing of the systems. -/
@[simp]
theorem lim_clsOver (hV : V ∈ 𝒜) (c : T.obj V) (d : T'.obj V) :
    P.lim 𝒜 (clsOver hV c) (clsOver hV d) = clsOver hV (P.app V c d) := P.limFun_clsOver hV c d

end Pairing

end AdditiveSystem

end TopComb
