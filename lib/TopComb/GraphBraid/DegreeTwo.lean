module

public import TopComb.GraphBraid.Connected
public import TopComb.GraphConfiguration.Leaves

/-!
# Vertices of degree two

A vertex of degree two that is not the vertex of a loop can be removed from a graph: its two edges
become one edge, and the realization does not change up to homeomorphism. Hence every connected
finite graph with a vertex of degree at least three has the same realization as a finite graph
without vertices of degree two, and the two graphs have the same number of vertices of degree at
least three. In this way the estimates for the homology of configuration spaces of graphs can be
stated with the number of vertices of degree at least three.

## Main definitions

* `TopComb.Multigraph.congrHomeomorph`: an isomorphism of graphs that can reverse edges induces a
  homeomorphism of the realizations.
* `TopComb.Multigraph.removeVertex`: the graph without a vertex of degree two.

## Main results

* `TopComb.Multigraph.nonempty_homeomorph_removeVertex`: **the removal of a vertex of degree two
  does not change the realization.**
* `TopComb.Multigraph.exists_homeomorph_degree_ne_two`: **every connected finite graph with a vertex
  of degree at least three has a homeomorphic model without vertices of degree two.**
* `TopComb.Multigraph.isZero_singularHomology_configuration_of_degree`: **the homology of the space
  of ordered points vanishes above the number of vertices of degree at least three.**

## References

* J. Świątkowski, *Estimates for homological dimension of configuration spaces of graphs*, Colloq.
  Math. 89 (2001), 69–79.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory TopComb.InverseBundle

namespace TopComb.Multigraph

universe u v u' v'

variable {V : Type u} {E : Type v} {V' : Type u'} {E' : Type v'}

/-! ### Isomorphisms that reverse edges -/

section Congr

variable {Γ : Multigraph V E} {Γ' : Multigraph V' E'}

/-- The parameter of an edge after a possible reversal. -/
def flipParam (c : Bool) (t : Ioo (0 : ℝ) 1) : Ioo (0 : ℝ) 1 :=
  if c then ⟨1 - t, by linarith [t.2.2], by linarith [t.2.1]⟩ else t

theorem flipParam_injective (c : Bool) : Function.Injective (flipParam c) := by
  intro s t h
  cases c
  · exact h
  · have h1 := congrArg Subtype.val h
    simp only [flipParam, ↓reduceIte] at h1
    exact Subtype.ext (by linarith)

theorem flipParam_flipParam (c : Bool) (t : Ioo (0 : ℝ) 1) : flipParam c (flipParam c t) = t := by
  cases c
  · rfl
  · exact Subtype.ext (by simp [flipParam])

/-- The map of realizations that is given by maps of the vertices and of the edges. The edge `e` is
reversed if `c e` is true. -/
def mapRealization (φV : V → V') (φE : E → E') (c : E → Bool) : Γ.Realization → Γ'.Realization
  | .vertex v => .vertex (φV v)
  | .edge e t => .edge (φE e) (flipParam (c e) t)

variable {φV : V → V'} {φE : E → E'} {c : E → Bool}

theorem mapRealization_char (h : ∀ e b, φV (Γ.ends e b) = Γ'.ends (φE e) (xor b (c e))) (e : E)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mapRealization φV φE c (Γ.char e t) : Γ'.Realization) =
      Γ'.char (φE e) (if c e then 1 - t else t) := by
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [char_zero, mapRealization, h]
    cases c e <;> simp
  · rcases ht.2.eq_or_lt with rfl | h1
    · rw [char_one, mapRealization, h]
      cases c e <;> simp
    · rw [char_of_mem ⟨h0, h1⟩, mapRealization, edge_eq_char]
      cases c e <;> rfl

theorem continuous_mapRealization (h : ∀ e b, φV (Γ.ends e b) = Γ'.ends (φE e) (xor b (c e))) :
    Continuous (mapRealization φV φE c : Γ.Realization → Γ'.Realization) :=
  continuous_of_continuousOn (fun e => ((continuous_char (Γ := Γ') (φE e)).comp
    (show Continuous fun t : ℝ => if c e then 1 - t else t by
      split_ifs <;> fun_prop)).continuousOn)
    fun e _ ht => mapRealization_char h e ht

/-- **An isomorphism of graphs that can reverse edges** induces a homeomorphism of the
realizations. -/
def congrHomeomorph (φV : V ≃ V') (φE : E ≃ E') (c : E → Bool)
    (h : ∀ e b, φV (Γ.ends e b) = Γ'.ends (φE e) (xor b (c e))) :
    Γ.Realization ≃ₜ Γ'.Realization where
  toFun := mapRealization φV φE c
  invFun := mapRealization φV.symm φE.symm fun e => c (φE.symm e)
  left_inv := by
    rintro (v | ⟨e, t⟩)
    · exact congrArg Realization.vertex (φV.symm_apply_apply v)
    · simp only [mapRealization, Equiv.symm_apply_apply, flipParam_flipParam]
  right_inv := by
    rintro (v | ⟨e, t⟩)
    · exact congrArg Realization.vertex (φV.apply_symm_apply v)
    · simp only [mapRealization, Equiv.apply_symm_apply, flipParam_flipParam]
  continuous_toFun := continuous_mapRealization h
  continuous_invFun := continuous_mapRealization fun e b => by
    rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply, Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false]

/-- An isomorphism of graphs that can reverse edges preserves the degrees. -/
theorem degree_congr (φV : V ≃ V') (φE : E ≃ E') (c : E → Bool)
    (h : ∀ e b, φV (Γ.ends e b) = Γ'.ends (φE e) (xor b (c e))) (v : V) :
    Γ'.degree (φV v) = Γ.degree v := by
  let f : E × Bool ≃ E' × Bool :=
    { toFun := fun x => (φE x.1, xor x.2 (c x.1))
      invFun := fun y => (φE.symm y.1, xor y.2 (c (φE.symm y.1)))
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  exact Nat.card_congr (f.subtypeEquiv fun x => by
    change _ ↔ Γ'.ends (φE x.1) (xor x.2 (c x.1)) = _
    rw [← h, φV.apply_eq_iff_eq]).symm

end Congr

/-! ### The removal of a vertex -/

variable {Γ : Multigraph V E}

/-- The vertex `v` is a vertex of exactly two edges `e` and `e'`. It is the end `b` of `e` and the
end `b'` of `e'`. -/
structure IsPassage (Γ : Multigraph V E) (v : V) (e : E) (b : Bool) (e' : E) (b' : Bool) :
    Prop where
  ne : e ≠ e'
  ends_eq : Γ.ends e b = v
  ends_eq' : Γ.ends e' b' = v
  eq_or_eq : ∀ a c, Γ.ends a c = v → (a = e ∧ c = b) ∨ (a = e' ∧ c = b')

variable {v : V} {e e' : E} {b b' : Bool}

theorem IsPassage.ends_not_ne (h : Γ.IsPassage v e b e' b') : Γ.ends e' (!b') ≠ v := fun h1 => by
  rcases h.eq_or_eq _ _ h1 with h2 | h2
  · exact h.ne h2.1.symm
  · exact Bool.not_ne_self b' h2.2

open Classical in
/-- **The graph without a vertex of degree two.** The edges `e` and `e'` at the vertex `v` are
replaced by one edge, which keeps the name `e`. -/
def removeVertex (Γ : Multigraph V E) (v : V) (e : E) (b : Bool) (e' : E) (b' : Bool)
    (h : Γ.IsPassage v e b e' b') : Multigraph {u // u ≠ v} {a // a ≠ e'} where
  ends a c := if ha : a.1 = e ∧ c = b then ⟨Γ.ends e' (!b'), h.ends_not_ne⟩
    else ⟨Γ.ends a c, fun h1 => (h.eq_or_eq _ _ h1).elim ha fun h2 => a.2 h2.1⟩

theorem removeVertex_ends (h : Γ.IsPassage v e b e' b') :
    (Γ.removeVertex v e b e' b' h).ends ⟨e, h.ne⟩ b = ⟨Γ.ends e' (!b'), h.ends_not_ne⟩ :=
  dite_eq_left ⟨rfl, rfl⟩

theorem removeVertex_ends_of_ne (h : Γ.IsPassage v e b e' b') {a : E} (ha : a ≠ e') {c : Bool}
    (hac : ¬(a = e ∧ c = b)) (hv : Γ.ends a c ≠ v) :
    (Γ.removeVertex v e b e' b' h).ends ⟨a, ha⟩ c = ⟨Γ.ends a c, hv⟩ :=
  dite_eq_right hac

/-- The graph arises from the graph without the vertex `v` by the subdivision of one edge. -/
theorem exists_congr_removeVertex (h : Γ.IsPassage v e b e' b') :
    ∃ (φV : V ≃ {u // u ≠ v} ⊕ ({⟨e, h.ne⟩} : Set {a // a ≠ e'}))
      (φE : E ≃ ((({⟨e, h.ne⟩} : Set {a // a ≠ e'})ᶜ : Set {a // a ≠ e'}) ⊕
        ({⟨e, h.ne⟩} : Set {a // a ≠ e'}) × Bool)) (c : E → Bool),
      (∀ u : {u // u ≠ v}, φV u = .inl u) ∧ ∀ a d, φV (Γ.ends a d) =
        ((Γ.removeVertex v e b e' b' h).subdivide {⟨e, h.ne⟩}).ends (φE a) (xor d (c a)) := by
  classical
  let s : ({⟨e, h.ne⟩} : Set {a // a ≠ e'}) := ⟨_, rfl⟩
  let φV : V → {u // u ≠ v} ⊕ ({⟨e, h.ne⟩} : Set {a // a ≠ e'}) := fun u =>
    if hu : u = v then .inr s else .inl ⟨u, hu⟩
  let φE : E → ((({⟨e, h.ne⟩} : Set {a // a ≠ e'})ᶜ : Set {a // a ≠ e'}) ⊕
      ({⟨e, h.ne⟩} : Set {a // a ≠ e'}) × Bool) := fun a =>
    if ha : a = e' then .inr (s, b) else if ha' : a = e then .inr (s, !b)
      else .inl ⟨⟨a, ha⟩, fun h1 => ha' (congrArg Subtype.val h1)⟩
  have hV : Function.Bijective φV := by
    constructor
    · intro u w huw
      by_cases hu : u = v <;> by_cases hw : w = v <;> simp_all [φV]
    · rintro (u | ⟨a, rfl⟩)
      · exact ⟨u, dite_eq_right u.2⟩
      · exact ⟨v, dite_eq_left rfl⟩
  have hE1 : φE e' = .inr (s, b) := dite_eq_left rfl
  have hE2 : φE e = .inr (s, !b) := (dite_eq_right h.ne).trans (dite_eq_left rfl)
  have hE3 : ∀ a (ha : a ≠ e') (ha' : a ≠ e), φE a = .inl ⟨⟨a, ha⟩, fun h1 =>
      ha' (congrArg Subtype.val h1)⟩ := fun a ha ha' => (dite_eq_right ha).trans (dite_eq_right ha')
  have hE : Function.Bijective φE := by
    constructor
    · intro a d had
      by_cases ha : a = e' <;> by_cases hd : d = e' <;> by_cases ha' : a = e <;>
        by_cases hd' : d = e <;> simp_all [φE]
    · rintro (⟨a, ha⟩ | ⟨⟨a, rfl⟩, d⟩)
      · exact ⟨a, hE3 _ a.2 fun h1 => ha (Subtype.ext h1)⟩
      · by_cases hd : d = b
        · exact ⟨e', by rw [hE1, hd]⟩
        · exact ⟨e, by rw [hE2, Bool.eq_not_of_ne hd]⟩
  have hmid : ∀ d, ((Γ.removeVertex v e b e' b' h).subdivide {⟨e, h.ne⟩}).ends (.inr (s, d)) (!d) =
      .inr s := fun d => by cases d <;> rfl
  have hout : ∀ d, ((Γ.removeVertex v e b e' b' h).subdivide {⟨e, h.ne⟩}).ends (.inr (s, d)) d =
      .inl ((Γ.removeVertex v e b e' b' h).ends ⟨e, h.ne⟩ d) := fun d => by cases d <;> rfl
  have hVv : φV v = .inr s := dite_eq_left rfl
  have hVne : ∀ u (hu : u ≠ v), φV u = .inl ⟨u, hu⟩ := fun u hu => dite_eq_right hu
  refine ⟨.ofBijective φV hV, .ofBijective φE hE, fun a => if a = e' then xor b' (!b) else false,
    fun u => hVne u u.2, fun a d => ?_⟩
  change φV _ = ((Γ.removeVertex v e b e' b' h).subdivide {⟨e, h.ne⟩}).ends (φE a)
    (xor d (if a = e' then xor b' (!b) else false))
  by_cases ha : a = e'
  · subst ha
    rw [ite_eq_left rfl, hE1]
    by_cases hd : d = b'
    · rw [hd, h.ends_eq', hVv, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, hmid]
    · obtain rfl : d = !b' := Bool.eq_not_of_ne hd
      rw [show xor (!b') (xor b' (!b)) = b by cases b <;> cases b' <;> rfl, hout,
        hVne _ h.ends_not_ne]
      exact congrArg Sum.inl (removeVertex_ends h).symm
  · rw [ite_eq_right ha, Bool.xor_false]
    by_cases ha' : a = e
    · subst ha'
      rw [hE2]
      by_cases hd : d = b
      · have h1 := hmid (!b)
        rw [Bool.not_not] at h1
        rw [hd, h.ends_eq, hVv, h1]
      · obtain rfl : d = !b := Bool.eq_not_of_ne hd
        rw [hout, hVne _ fun h1 => (h.eq_or_eq _ _ h1).elim (fun h2 => hd h2.2) fun h2 => ha h2.1]
        exact congrArg Sum.inl (removeVertex_ends_of_ne h ha (fun h2 => hd h2.2) _).symm
    · have h1 : Γ.ends a d ≠ v := fun h1 => (h.eq_or_eq _ _ h1).elim (fun h2 => ha' h2.1)
        fun h2 => ha h2.1
      rw [hE3 a ha ha', hVne _ h1]
      exact congrArg Sum.inl (removeVertex_ends_of_ne h ha (fun h2 => ha' h2.1) _).symm

/-- **The removal of a vertex of degree two does not change the realization** up to
homeomorphism. -/
theorem nonempty_homeomorph_removeVertex (h : Γ.IsPassage v e b e' b') :
    Nonempty (Γ.Realization ≃ₜ (Γ.removeVertex v e b e' b' h).Realization) := by
  obtain ⟨φV, φE, c, -, hc⟩ := exists_congr_removeVertex h
  exact ⟨(congrHomeomorph φV φE c hc).trans (subdivideHomeomorph _ _)⟩

/-- The other vertices keep their degrees. -/
theorem degree_removeVertex (h : Γ.IsPassage v e b e' b') (u : {u // u ≠ v}) :
    (Γ.removeVertex v e b e' b' h).degree u = Γ.degree u := by
  obtain ⟨φV, φE, c, hφ, hc⟩ := exists_congr_removeVertex h
  rw [← degree_congr φV φE c hc, hφ, degree_subdivide_inl]

/-- The removed vertex has degree two. -/
theorem IsPassage.degree_eq_two (h : Γ.IsPassage v e b e' b') : Γ.degree v = 2 := by
  rw [degree, Nat.card_eq_two_iff]
  refine ⟨⟨(e, b), h.ends_eq⟩, ⟨(e', b'), h.ends_eq'⟩, fun h1 =>
    h.ne (congrArg (fun x => x.1.1) h1), eq_univ_of_forall fun ⟨⟨a, c⟩, ha⟩ => ?_⟩
  rcases h.eq_or_eq a c ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- In a connected graph with a vertex of degree at least three, a vertex of degree two is a vertex
of two different edges. -/
theorem exists_isPassage [ConnectedSpace Γ.Realization] (hw : ∃ w, 3 ≤ Γ.degree w)
    (hv : Γ.degree v = 2) : ∃ e b e' b', Γ.IsPassage v e b e' b' := by
  obtain ⟨⟨⟨e, b⟩, h1⟩, ⟨⟨e', b'⟩, h2⟩, hne, hu⟩ := Nat.card_eq_two_iff.1 hv
  have h3 : ∀ a c, Γ.ends a c = v → (a = e ∧ c = b) ∨ (a = e' ∧ c = b') := fun a c hac => by
    have h4 : (⟨(a, c), hac⟩ : {h : E × Bool // Γ.ends h.1 h.2 = v}) ∈
        ({⟨(e, b), h1⟩, ⟨(e', b'), h2⟩} : Set _) := hu ▸ mem_univ _
    rcases h4 with h4 | h4
    · exact Or.inl (Prod.ext_iff.1 (congrArg Subtype.val h4))
    · exact Or.inr (Prod.ext_iff.1 (congrArg Subtype.val h4))
  refine ⟨e, b, e', b', fun he => ?_, h1, h2, h3⟩
  -- otherwise the edge is a loop without neighbours, and the graph has no other edge
  subst he
  have h5 : ∀ c, Γ.ends e c = v := fun c => by
    have h6 : b' ≠ b := fun h6 => hne (by subst h6; rfl)
    by_cases hc : c = b
    · rwa [hc]
    · rwa [Bool.eq_not_of_ne hc, ← Bool.eq_not_of_ne h6]
  have h7 : ∀ a, a = e := fun a => by
    obtain ⟨w⟩ := (exists_reachable_edgeGraph (Γ := Γ) a).2 e
    cases w with
    | nil => rfl
    | cons h8 w =>
      obtain ⟨hne, c, c', h9⟩ := h8
      rw [h5] at h9
      exact absurd ((h3 _ _ h9.symm).elim And.left And.left).symm hne
  obtain ⟨w, hw⟩ := hw
  have h8 : Γ.degree w ≤ Nat.card Bool :=
    Nat.card_le_card_of_injective (fun h => h.1.2) fun h h' hh =>
      Subtype.ext (Prod.ext ((h7 _).trans (h7 _).symm) hh)
  rw [Nat.card_eq_fintype_card, Fintype.card_bool] at h8
  omega

/-- **The model without vertices of degree two.** Every connected finite graph with a vertex of
degree at least three has the same realization, up to homeomorphism, as a finite graph without
vertices of degree two, and the number of vertices of degree at least three is the same. -/
theorem exists_homeomorph_degree_ne_two [Finite V] [Finite E] (Γ : Multigraph V E)
    [ConnectedSpace Γ.Realization] (hw : ∃ w, 3 ≤ Γ.degree w) :
    ∃ (V' : Type u) (E' : Type v) (_ : Finite V') (_ : Finite E') (Γ' : Multigraph V' E'),
      Nonempty (Γ.Realization ≃ₜ Γ'.Realization) ∧ (∀ v, Γ'.degree v ≠ 2) ∧
        {v | 3 ≤ Γ'.degree v}.ncard = {v | 3 ≤ Γ.degree v}.ncard := by
  obtain ⟨m, hm⟩ : ∃ m, Nat.card V = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing V E with
  | ind m ih =>
    by_cases hv : ∀ v, Γ.degree v ≠ 2
    · exact ⟨V, E, inferInstance, inferInstance, Γ, ⟨.refl _⟩, hv, rfl⟩
    · push Not at hv
      obtain ⟨v, hv⟩ := hv
      obtain ⟨e, b, e', b', h⟩ := exists_isPassage hw hv
      obtain ⟨f⟩ := nonempty_homeomorph_removeVertex h
      have : ConnectedSpace (Γ.removeVertex v e b e' b' h).Realization :=
        f.surjective.connectedSpace f.continuous
      obtain ⟨w, hw⟩ := hw
      have hwv : w ≠ v := fun h1 => by
        rw [h1, hv] at hw
        omega
      obtain ⟨V', E', i, i', Γ', ⟨g⟩, h1, h2⟩ := ih _ (by
        rw [← hm]
        exact Finite.card_subtype_lt (x := v) fun h1 => h1 rfl)
        (Γ.removeVertex v e b e' b' h) ⟨⟨w, hwv⟩, by rwa [degree_removeVertex]⟩ rfl
      refine ⟨V', E', i, i', Γ', ⟨f.trans g⟩, h1, h2.trans ?_⟩
      rw [← ncard_image_of_injective _ Subtype.val_injective]
      congr 1
      ext u
      refine ⟨?_, fun hu => ?_⟩
      · rintro ⟨u, hu, rfl⟩
        rwa [mem_ofPred_eq, degree_removeVertex] at hu
      · have huv : u ≠ v := fun h1 => by
          rw [mem_ofPred_eq, h1, hv] at hu
          omega
        exact ⟨⟨u, huv⟩, by rwa [mem_ofPred_eq, degree_removeVertex], rfl⟩

/-- **The homology of configuration spaces of graphs** (J. Świątkowski, *Estimates for homological
dimension of configuration spaces of graphs*, Colloq. Math. 89 (2001)). For a connected finite graph
with a vertex of degree at least three, the homology of the space of `n` ordered points vanishes,
with arbitrary coefficients, in all degrees above the number of points and in all degrees above the
number of vertices of degree at least three. -/
theorem isZero_singularHomology_configuration_of_degree [Finite V] [Finite E]
    (Γ : Multigraph V E) [ConnectedSpace Γ.Realization] (hw : ∃ w, 3 ≤ Γ.degree w) (n : ℕ)
    {k : Type (max u v)} [Ring k] (M : ModuleCat.{max u v} k) {i : ℕ}
    (hi : min n {v | 3 ≤ Γ.degree v}.ncard < i) :
    Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor.{max u v} (ModuleCat.{max u v} k)
      i).obj M).obj (TopCat.of (OrderedConfiguration Γ.Realization n))) := by
  obtain ⟨V', E', _, _, Γ', ⟨f⟩, h1, h2⟩ := exists_homeomorph_degree_ne_two Γ hw
  have h3 : {v | 2 ≤ Γ'.degree v} = {v | 3 ≤ Γ'.degree v} := by
    ext v
    have := h1 v
    simp only [mem_ofPred_eq]
    omega
  refine (isZero_singularHomology_configuration Γ' n M (i := i) (by rwa [h3, h2])).of_iso
    (((AlgebraicTopology.singularHomologyFunctor.{max u v} (ModuleCat.{max u v} k) i).obj M).mapIso
      (TopCat.isoOfHomeo (configurationCongr f n)))

end TopComb.Multigraph
