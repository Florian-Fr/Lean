module

public import TopComb.EquivariantHomotopy.StableTheories.SetSuspension
public import TopComb.EquivariantHomotopy.StableTheories.StableExtension
public import TopComb.EquivariantHomotopy.StableStem.PermutationRep

/-!
# Collapse maps for finite `G`-sets and transfer maps

Let `f : S → T` be a map of finite `G`-sets. An embedding of `S` in a representation `V` gives, for
each `s ∈ S`, the collapse map `c_s : S^V → S^V` onto a small ball about the point `s`. The transfer
map of `f` is the pointed `G`-map

`S^V ∧ T⁺ ∧ X → S^V ∧ S⁺ ∧ X`, `v ∧ t ∧ x ↦ c_s(v) ∧ s ∧ x`,

where `s` is the element of `f⁻¹(t)` with `c_s(v) ≠ ∞` if there is one, and the image is the base
point otherwise.

* `CollapseData V f`: families `(c_s)` of pointed self-maps of `S^V` which are compatible with the
  action of `G` and have disjoint supports for the points `s` in the same fibre of `f`.
* `CollapseData.IsHomotopicId`: the family is homotopic to the family of identity maps, not
  necessarily through families with disjoint supports.
* `CollapseData.transferMap`: the map `S^V ∧ T⁺ ∧ X → S^V ∧ S⁺ ∧ X` of a family.
* `CollapseData.ofPoints`: the family of an embedding.

The construction is used for the canonical Mackey structure of T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, II.(9.16), Exercise 5, p. 168.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set unitInterval Topology TauCeti

open scoped OnePoint

universe u v w

namespace TopComb

open PointedGSpace

variable {G : Type u} [Group G]

/-- **Families of collapse maps** for a map `f : S → T` of `G`-sets: pointed maps `c_s : S^V → S^V`
for `s ∈ S` with `c_{g s}(g v) = g c_s(v)`, such that for two different points `s`, `s'` in the same
fibre of `f` one of the values `c_s(v)`, `c_{s'}(v)` is the point `∞`. -/
structure CollapseData (V : ComplexRep G) {S T : Type u} [MulAction G S] [MulAction G T]
    (f : S →[G] T) where
  /-- The maps `c_s`. -/
  toFun : S → OnePoint V → OnePoint V
  continuous : ∀ s, Continuous (toFun s)
  map_infty : ∀ s, toFun s ∞ = ∞
  map_smul : ∀ (g : G) s v, toFun (g • s) (g • v) = g • toFun s v
  disjoint : ∀ s s', f s = f s' → s ≠ s' → ∀ v, toFun s v = ∞ ∨ toFun s' v = ∞

namespace CollapseData

variable {V : ComplexRep G} {S T U : Type u} [MulAction G S] [MulAction G T] [MulAction G U]
  {f : S →[G] T}

/-- The family `(c_s)` is **homotopic to the family of identity maps**. -/
def IsHomotopicId (c : CollapseData V f) : Prop :=
  ∃ H : I → S → OnePoint V → OnePoint V, (∀ s, Continuous fun p : I × OnePoint V ↦ H p.1 s p.2) ∧
    (∀ t s, H t s ∞ = ∞) ∧ (∀ t (g : G) s v, H t (g • s) (g • v) = g • H t s v) ∧
      (∀ s v, H 0 s v = c.toFun s v) ∧ ∀ s v, H 1 s v = v

/-! ### The underlying function of the transfer map -/

section Fun

variable [TopologicalSpace G] [DiscreteTopology G] {X : PointedGSpace.{u} G}

open Classical in
/-- The function `(v, t, x) ↦ c_s(v) ∧ s ∧ x`, where `s` is the point over `t` with
`c_s(v) ≠ ∞`. -/
def transferFun (f : S →[G] T) (X : PointedGSpace.{u} G) (c : S → OnePoint V → OnePoint V)
    (v : OnePoint V) (t : T) (x : X) : (suspension V).obj (setSmash S X) :=
  if h : ∃ s, f s = t ∧ c s v ≠ ∞ then SetSuspension.mk V X (c h.choose v) h.choose x
    else ((suspension V).obj (setSmash S X)).pt

variable {c : S → OnePoint V → OnePoint V}

/-- The value of the transfer function if at most one point `s` over `t` satisfies `c_s(v) ≠ ∞`. -/
theorem transferFun_eq {v : OnePoint V} {t : T} {s : S} (hs : f s = t)
    (h : ∀ s', f s' = t → s' ≠ s → c s' v = ∞) (x : X) :
    transferFun f X c v t x = SetSuspension.mk V X (c s v) s x := by
  by_cases hc : c s v = ∞
  · have h1 : ¬ ∃ s, f s = t ∧ c s v ≠ ∞ := by
      rintro ⟨s', h1, h2⟩
      by_cases h3 : s' = s
      · exact h2 (h3 ▸ hc)
      · exact h2 (h s' h1 h3)
    rw [transferFun, dite_eq_right h1, hc, SetSuspension.mk_infty]
  · have h1 : ∃ s, f s = t ∧ c s v ≠ ∞ := ⟨s, hs, hc⟩
    have h2 : h1.choose = s := by
      by_contra h3
      exact h1.choose_spec.2 (h _ h1.choose_spec.1 h3)
    rw [transferFun, dite_eq_left h1, h2]

theorem transferFun_of_forall_ne {t : T} (h : ∀ s, f s ≠ t) (v : OnePoint V) (x : X) :
    transferFun f X c v t x = ((suspension V).obj (setSmash S X)).pt :=
  dite_eq_right fun ⟨s, hs, _⟩ ↦ h s hs

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- If the maps `c_s` have disjoint supports, then there is no point over `t`, or a point `s` over
`t` such that `c_{s'}(v) = ∞` for the other points `s'` over `t`. -/
theorem exists_or_forall_ne
    (hd : ∀ s s', f s = f s' → s ≠ s' → ∀ v, c s v = ∞ ∨ c s' v = ∞) (v : OnePoint V) (t : T) :
    (∃ s, f s = t ∧ ∀ s', f s' = t → s' ≠ s → c s' v = ∞) ∨ ∀ s, f s ≠ t := by
  by_cases h : ∃ s, f s = t
  · left
    by_cases h' : ∃ s, f s = t ∧ c s v ≠ ∞
    · obtain ⟨s, hs, hs'⟩ := h'
      exact ⟨s, hs, fun s' h1 h2 ↦ (hd s' s (h1.trans hs.symm) h2 v).resolve_right hs'⟩
    · obtain ⟨s, hs⟩ := h
      exact ⟨s, hs, fun s' h1 _ ↦ by_contra fun h2 ↦ h' ⟨s', h1, h2⟩⟩
  · exact Or.inr (not_exists.1 h)

/-- Continuity of the transfer function for families of maps `c_s` which depend on a parameter. -/
theorem continuous_transferFun [Finite S] {P : Type*} [TopologicalSpace P]
    {c : P → S → OnePoint V → OnePoint V}
    (hc : ∀ s, Continuous fun p : P × OnePoint V ↦ c p.1 s p.2)
    (hd : ∀ q s s', f s = f s' → s ≠ s' → ∀ v, c q s v = ∞ ∨ c q s' v = ∞) (t : T) :
    Continuous fun p : (P × OnePoint V) × X ↦ transferFun f X (c p.1.1) p.1.2 t p.2 := by
  let C : Option {s // f s = t} → Set ((P × OnePoint V) × X) := fun o ↦
    o.elim {_p | ∀ s, f s ≠ t} fun s ↦ {p | ∀ s', f s' = t → s' ≠ s.1 → c p.1.1 s' p.1.2 = ∞}
  refine (locallyFinite_of_finite C).continuous (eq_univ_of_forall fun p ↦ ?_) ?_ ?_
  · obtain ⟨s, hs, h⟩ | h := exists_or_forall_ne (hd p.1.1) p.1.2 t
    · exact mem_iUnion.2 ⟨some ⟨s, hs⟩, h⟩
    · exact mem_iUnion.2 ⟨none, h⟩
  · rintro (_ | s)
    · exact isClosed_const
    · have h1 : C (some s) = ⋂ s', ⋂ (_ : f s' = t), ⋂ (_ : s' ≠ s.1),
          (fun p : (P × OnePoint V) × X ↦ c p.1.1 s' p.1.2) ⁻¹' {∞} := by
        ext p
        simp only [mem_iInter]
        rfl
      rw [h1]
      exact isClosed_iInter fun s' ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        OnePoint.isClosed_infty.preimage ((hc s').comp continuous_fst)
  · rintro (_ | s)
    · exact (continuousOn_const (c := ((suspension V).obj (setSmash S X)).pt)).congr
        fun p hp ↦ transferFun_of_forall_ne hp _ _
    · refine ContinuousOn.congr (f := fun p : (P × OnePoint V) × X ↦
        SetSuspension.mk V X (c p.1.1 s.1 p.1.2) s.1 p.2) ?_ fun p hp ↦ transferFun_eq s.2 hp _
      exact (SetSuspension.continuous_mk_comp V ((hc s.1).comp continuous_fst) s.1
        continuous_snd).continuousOn

theorem transferFun_infty (hc : ∀ s, c s ∞ = ∞) (t : T) (x : X) :
    transferFun f X c ∞ t x = ((suspension V).obj (setSmash S X)).pt :=
  dite_eq_right fun ⟨s, _, h⟩ ↦ h (hc s)

theorem transferFun_pt (v : OnePoint V) (t : T) :
    transferFun f X c v t X.pt = ((suspension V).obj (setSmash S X)).pt := by
  by_cases h : ∃ s, f s = t ∧ c s v ≠ ∞
  · rw [transferFun, dite_eq_left h, SetSuspension.mk_pt]
  · exact dite_eq_right h

theorem transferFun_smul (hc : ∀ (g : G) s v, c (g • s) (g • v) = g • c s v)
    (hd : ∀ s s', f s = f s' → s ≠ s' → ∀ v, c s v = ∞ ∨ c s' v = ∞) (g : G) (v : OnePoint V)
    (t : T) (x : X) :
    transferFun f X c (g • v) (g • t) (g • x) = g • transferFun f X c v t x := by
  obtain ⟨s, hs, h⟩ | h := exists_or_forall_ne hd v t
  · rw [transferFun_eq hs h, SetSuspension.smul_mk, ← hc]
    refine transferFun_eq (by rw [f.map_smul, hs]) (fun s' h1 h2 ↦ ?_) _
    have h3 := h (g⁻¹ • s') (by rw [f.map_smul, h1, inv_smul_smul])
      fun h3 ↦ h2 (inv_smul_eq_iff.1 h3)
    have h4 := hc g (g⁻¹ • s') v
    rw [smul_inv_smul, h3] at h4
    exact h4
  · rw [transferFun_of_forall_ne h, ((suspension V).obj (setSmash S X)).smul_pt]
    exact transferFun_of_forall_ne (fun s hs ↦ h (g⁻¹ • s) (by
      rw [f.map_smul, hs, inv_smul_smul])) _ _

end Fun

/-! ### The transfer map -/

section Map

variable [TopologicalSpace G] [DiscreteTopology G] [Finite S]

/-- **The transfer map** `S^V ∧ T⁺ ∧ X → S^V ∧ S⁺ ∧ X` of a family of collapse maps for
`f : S → T`. -/
def transferMap (c : CollapseData V f) (X : PointedGSpace.{u} G) :
    (suspension V).obj (setSmash T X) ⟶ (suspension V).obj (setSmash S X) :=
  SetSuspension.desc V (transferFun f X c.toFun)
    (fun t ↦ (continuous_transferFun (P := PUnit.{1}) (c := fun _ ↦ c.toFun)
      (fun s ↦ (c.continuous s).comp continuous_snd) (fun _ ↦ c.disjoint) t).comp
        (by fun_prop : Continuous fun p : OnePoint V × X ↦ ((PUnit.unit, p.1), p.2)))
    (transferFun_smul c.map_smul c.disjoint) (transferFun_infty c.map_infty) transferFun_pt

variable {X : PointedGSpace.{u} G}

theorem transferMap_mk (c : CollapseData V f) (v : OnePoint V) (t : T) (x : X) :
    (map (c.transferMap X)).1 (SetSuspension.mk V X v t x) = transferFun f X c.toFun v t x :=
  SetSuspension.desc_mk V _ _ _ _ _ v t x

/-- Transfer maps of homotopic families are homotopic, if the families in the homotopy have disjoint
supports. -/
theorem transferMap_homotopic {c c' : CollapseData V f} (H : I → S → OnePoint V → OnePoint V)
    (hc : ∀ s, Continuous fun p : I × OnePoint V ↦ H p.1 s p.2) (hv : ∀ t s, H t s ∞ = ∞)
    (hG : ∀ t (g : G) s v, H t (g • s) (g • v) = g • H t s v)
    (hd : ∀ t s s', f s = f s' → s ≠ s' → ∀ v, H t s v = ∞ ∨ H t s' v = ∞)
    (h0 : ∀ s v, H 0 s v = c.toFun s v) (h1 : ∀ s v, H 1 s v = c'.toFun s v)
    (X : PointedGSpace.{u} G) : Homotopic (c.transferMap X) (c'.transferMap X) := by
  refine SetSuspension.homotopic_of V (fun t v s x ↦ transferFun f X (H t) v s x)
    (continuous_transferFun hc hd) (fun t ↦ transferFun_smul (hG t) (hd t))
    (fun t ↦ transferFun_infty (hv t)) (fun _ ↦ transferFun_pt) (fun v s x ↦ ?_) fun v s x ↦ ?_
  · rw [transferMap_mk, show H 0 = c.toFun from funext fun s ↦ funext (h0 s)]
  · rw [transferMap_mk, show H 1 = c'.toFun from funext fun s ↦ funext (h1 s)]

/-- The transfer map is natural in `X`. -/
theorem transferMap_naturality (c : CollapseData V f) {X Y : PointedGSpace.{u} G} (k : X ⟶ Y) :
    c.transferMap X ≫ (suspension V).map (SetSmash.mapRight S k) =
      (suspension V).map (SetSmash.mapRight T k) ≫ c.transferMap Y := by
  refine SetSuspension.hom_ext V fun v t x ↦ ?_
  refine (congrArg (map ((suspension V).map (SetSmash.mapRight S k))).1
    (c.transferMap_mk v t x)).trans (Eq.trans ?_ (c.transferMap_mk v t _).symm)
  obtain ⟨s, hs, h⟩ | h := exists_or_forall_ne c.disjoint v t
  · rw [transferFun_eq hs h, transferFun_eq hs h]
    rfl
  · rw [transferFun_of_forall_ne h, transferFun_of_forall_ne h]
    exact (map ((suspension V).map (SetSmash.mapRight S k))).2

end Map

end CollapseData

end TopComb
