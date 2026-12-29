module

public import TopComb.GraphAsymptotics.TensorDimension
public import TopComb.GraphAsymptotics.VertexTor

/-!
# A link between two multisets

For a module of tuples of words and multisets, this file studies the vertex map for a link between
two different multisets `m₁` and `m₂`. After a change of coordinates, the link acts by the addition
of letters to `m₁` alone. So the module is the tensor product of the module for the tuples without
`m₁` and of the polynomial ring for `m₁`, and the functors `Tor_p` for the link have the factor
`Tor_p` of the complex of one variable. The dimensions of the latter are padded bounded with the
exponent `0`, and therefore the link removes the contribution of `m₁` to the exponent.

## Main definitions

* `TopComb.GraphAsymptotics.EndPlacement.eraseSet`: the placement of ends without a multiset.

## Main results

* `TopComb.GraphAsymptotics.EndPlacement.nonempty_tensor_isolate_iso`: the module of tuples, after
  the change of coordinates, is a tensor product.
* `TopComb.GraphAsymptotics.EndPlacement.hasPaddedDim_coneTor_append_link`: **the bound for a link
  between two multisets**, in terms of the tuples without `m₁`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Function
open scoped Classical

universe u

namespace TopComb.GraphAsymptotics

variable {X W M : Type u} {F : Type u} [Field F]

/-- The composition of a difference with a morphism, if one of the two terms is zero. -/
theorem sub_comp_eq_of_eq_zero {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] {A B A' B' : 𝒜}
    {f f' : A ⟶ B} {g g' : A' ⟶ B'} {s : A ⟶ A'} {t : B ⟶ B'} (h : f ≫ t = s ≫ (g - g'))
    (h' : f' = 0) : (f - f') ≫ t = s ≫ (g - g') ∧ (f' - f) ≫ t = s ≫ (g' - g) := by
  constructor
  · rw [h', sub_zero, h]
  · rw [h', zero_sub, Preadditive.neg_comp, h, ← Preadditive.comp_neg, neg_sub]

/-- An end of a component different from the multiset `m₁`, as an end for the other components. -/
def ComponentEnd.eraseSet (m₁ : M) : ComponentEnd W M → Option (ComponentEnd W {m // m ≠ m₁})
  | .inl x => some (.inl x)
  | .inr m => if h : m ≠ m₁ then some (.inr ⟨m, h⟩) else none

theorem ComponentEnd.eraseSet_eq_some {m₁ : M} {z : ComponentEnd W M}
    {y : ComponentEnd W {m // m ≠ m₁}} :
    z.eraseSet m₁ = some y ↔ z = y.mapPart id Subtype.val := by
  rcases z with x | m <;> rcases y with y | m'
  · simp [ComponentEnd.eraseSet, ComponentEnd.mapPart]
  · simp [ComponentEnd.eraseSet, ComponentEnd.mapPart]
  · simp [ComponentEnd.eraseSet, ComponentEnd.mapPart]
  · by_cases h : m = m₁
    · subst h
      simpa [ComponentEnd.eraseSet, ComponentEnd.mapPart] using m'.2.symm
    · simp [ComponentEnd.eraseSet, ComponentEnd.mapPart, h, Subtype.ext_iff]

theorem ComponentEnd.eraseSet_eq_none {m₁ : M} {z : ComponentEnd W M} :
    z.eraseSet m₁ = none ↔ z = .inr m₁ := by
  rcases z with x | m
  · simp [ComponentEnd.eraseSet]
  · simp [ComponentEnd.eraseSet]

namespace EndPlacement

variable (ε : EndPlacement X W M) {m₁ m₂ : M} {h₁ h₂ : X}

/-- **The placement without the multiset `m₁`.** The end `h₂` and the ends at `m₁` have no
component. -/
def eraseSet (m₁ : M) (h₂ : X) : EndPlacement X W {m // m ≠ m₁} where
  place x := if x = h₂ then none else (ε.place x).bind (ComponentEnd.eraseSet m₁)
  eq_of_eq {h h' x} h1 h2 := by
    have key {h : X} (h1 : (if h = h₂ then none else
        (ε.place h).bind (ComponentEnd.eraseSet m₁)) =
          (some (.inl x) : Option (ComponentEnd W {m // m ≠ m₁}))) : ε.place h = some (.inl x) := by
      split_ifs at h1
      obtain ⟨z, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
      exact h3.trans (congrArg some (ComponentEnd.eraseSet_eq_some.1 h4))
    exact ε.eq_of_eq (key h1) (key h2)

/-- The placement of the end `h₁` at a single multiset. -/
def oneSet (h₁ : X) : EndPlacement X PEmpty.{u + 1} PUnit.{u + 1} where
  place x := if x = h₁ then some (.inr PUnit.unit) else none
  eq_of_eq {_ _ x} _ _ := x.1.elim

variable {ε}

theorem eraseSet_place_eq_some {x : X} {y : ComponentEnd W {m // m ≠ m₁}} :
    (ε.eraseSet m₁ h₂).place x = some y ↔
      x ≠ h₂ ∧ ε.place x = some (y.mapPart id Subtype.val) := by
  change (if x = h₂ then none else (ε.place x).bind (ComponentEnd.eraseSet m₁)) = some y ↔ _
  split_ifs with h
  · simp [h]
  · rw [Option.bind_eq_some_iff]
    simp only [ComponentEnd.eraseSet_eq_some, exists_eq_right, ne_eq, h, not_false_eq_true,
      true_and]

theorem eraseSet_place_eq_none {x : X} : (ε.eraseSet m₁ h₂).place x = none ↔
    ε.place x = none ∨ x ∈ ε.isolatedEnds m₁ h₂ := by
  change (if x = h₂ then none else (ε.place x).bind (ComponentEnd.eraseSet m₁)) = none ↔ _
  split_ifs with h
  · simp [h, isolatedEnds]
  · rw [Option.bind_eq_none_iff]
    rcases h1 : ε.place x with _ | z
    · simp
    · simp [ComponentEnd.eraseSet_eq_none, isolatedEnds, h, h1]

theorem isolate_place_eq_none {x : X} (h : x ≠ h₁)
    (h' : (ε.eraseSet m₁ h₂).place x = none) : (ε.isolate m₁ h₁ h₂).place x = none := by
  refine (ite_eq_right h).trans ?_
  rcases eraseSet_place_eq_none.1 h' with h1 | h1
  · rw [h1]
    exact ite_self _
  · exact ite_eq_left h1

variable (hx : ε.place h₁ = some (.inr m₁))
include hx

theorem isPart_eraseSet :
    IsPart (ε.eraseSet m₁ h₂) (ε.isolate m₁ h₁ h₂) id Subtype.val where
  injective_left := injective_id
  injective_right := Subtype.val_injective
  place_of_some {x y} h := by
    obtain ⟨-, h1⟩ := eraseSet_place_eq_some.1 h
    refine (isolate_place_of_notMem hx fun h2 => ?_).trans h1
    exact Option.some_ne_none y (h.symm.trans (eraseSet_place_eq_none.2 (.inr h2)))
  ne_of_none {x z} h h' y := by
    by_cases h1 : x = h₁
    · subst h1
      obtain rfl := Option.some_injective _ (h'.symm.trans ε.isolate_place_self)
      rcases y with y | m
      · exact Sum.inr_ne_inl
      · exact fun h2 => m.2 (Sum.inr_injective h2).symm
    · cases h'.symm.trans (isolate_place_eq_none h1 h)

omit hx in
theorem isPart_oneSet : IsPart (oneSet h₁) (ε.isolate m₁ h₁ h₂) PEmpty.elim fun _ => m₁ where
  injective_left := injective_of_subsingleton _
  injective_right := injective_of_subsingleton _
  place_of_some {x y} h := by
    replace h : (if x = h₁ then some (.inr PUnit.unit) else none) = some y := h
    split_ifs at h with h1
    obtain rfl := Option.some_injective _ h
    rw [h1]
    exact ε.isolate_place_self
  ne_of_none {x z} h h' y := by
    have h1 : x ≠ h₁ := fun h1 => Option.some_ne_none _ ((ite_eq_left h1).symm.trans h)
    have h2 : x ∉ ε.isolatedEnds m₁ h₂ := fun h2 =>
      Option.some_ne_none _ (h'.symm.trans ((ite_eq_right h1).trans (ite_eq_left h2)))
    have h3 : ε.place x = some z := ((ite_eq_right h1).trans (ite_eq_right h2)).symm.trans h'
    rcases y with y | m
    · exact y.1.elim
    · rcases z with z | m'
      · exact Sum.inl_ne_inr
      · exact fun h4 => ne_of_notMem_isolatedEnds h2 h3 (congrArg Sum.inr (Sum.inr_injective h4))

variable [Fintype X] [Finite W] [Finite M] {I : Type}

/-- **The module after the change of coordinates as a tensor product** of the module for the tuples
without `m₁` and of the module for `m₁`. -/
theorem nonempty_tensor_isolate_iso :
    Nonempty (((ε.eraseSet m₁ h₂).letterSet I).tensor.obj ((oneSet h₁).partModule I F) ≅
      (ε.isolate m₁ h₁ h₂).partModule I F) := by
  refine nonempty_tensor_partModule_iso I F (isPart_eraseSet hx) isPart_oneSet ⟨?_, ?_⟩ ⟨?_, ?_⟩
    (fun x h h' => ?_) fun x h => ?_
  · rintro (w | w) (w' | w') h
    exacts [congrArg _ h, w'.elim, w.elim, w.elim]
  · exact fun w => ⟨.inl w, rfl⟩
  · rintro (m | m) (m' | m') h
    exacts [congrArg _ (Subtype.ext h), (m.2 h).elim, (m'.2 h.symm).elim, rfl]
  · exact fun m => if h : m = m₁ then ⟨.inr PUnit.unit, h.symm⟩ else ⟨.inl ⟨m, h⟩, rfl⟩
  · exact isolate_place_eq_none (fun h1 => Option.some_ne_none _ ((ite_eq_left h1).symm.trans h')) h
  · refine ite_eq_right fun h1 => h (eraseSet_place_eq_none.2 (.inr (.inr ?_)))
    rw [h1, hx]

omit hx in
/-- **The bound for a link between two multisets.** Let the pair `a` be a link between the multisets
`m₁` and `m₂`, and let `l` be vertices whose ends are neither at `m₁` nor in the pair. Then the
dimensions of `Tor_p` for `l` and the link are padded bounded with the exponent for `l` and for the
tuples without `m₁`. -/
theorem hasPaddedDim_coneTor_append_link (hm : m₁ ≠ m₂) {a : Bool → X} {b : Bool}
    (hx : ε.place (a b) = some (.inr m₁)) (hx' : ε.place (a !b) = some (.inr m₂))
    {l : List (ConeDatum X)}
    (hl : ∀ v ∈ l, ∀ x ∈ v.ends, (ε.eraseSet m₁ (a !b)).place x ≠ none) {d : ℕ}
    (h : ∀ r, HasPaddedDim d ((coneTor l r).obj ((ε.eraseSet m₁ (a !b)).partModule ℕ F)))
    (p : ℕ) :
    HasPaddedDim d ((coneTor (l ++ [pairCone a]) p).obj (ε.partModule ℕ F)) := by
  refine HasPaddedDim.coneTor_append_singleton l (fun q r => ?_) p
  have hne : a b ≠ a !b := fun h1 =>
    hm (Sum.inr_injective (Option.some_injective _ (hx.symm.trans ((congrArg _ h1).trans hx'))))
  let E := ε.isolatedEnds m₁ (a !b)
  let P := (ε.isolate m₁ (a b) (a !b)).partModule ℕ F
  let S := (oneSet (a b)).partModule ℕ F
  let Q := (ε.eraseSet m₁ (a !b)).letterSet ℕ
  have h1 : ∀ v ∈ l, Disjoint v.ends E := fun v hv => Set.disjoint_left.2 fun x h1 h2 =>
    hl v hv x h1 (eraseSet_place_eq_none.2 (.inr h2))
  obtain ⟨e, he⟩ := exists_iso_isolate (F := F) ℕ hm hx hx'
  obtain ⟨e₁⟩ := nonempty_killEnds_coneTor_singleton_iso (w := pairCone a) e (fun c k i => by
    obtain ⟨h2, h3⟩ := he c i
    cases b
    · exact (sub_comp_eq_of_eq_zero h2 h3).1
    · exact (sub_comp_eq_of_eq_zero h2 h3).2) q
  obtain ⟨e₂⟩ := nonempty_tensor_isolate_iso (F := F) (h₂ := a !b) (I := ℕ) hx
  have h4 : ∀ v ∈ [pairCone a], Disjoint v.ends Q.ends := fun v hv => by
    obtain rfl := List.mem_singleton.1 hv
    refine Set.disjoint_left.2 fun x hx1 hx2 => hx2 (eraseSet_place_eq_none.2 (.inr ?_))
    obtain ⟨b', rfl⟩ := hx1
    by_cases h5 : b' = b
    · exact .inr (h5 ▸ hx)
    · exact .inl (congrArg a (Bool.eq_not_of_ne h5))
  let e₃ : (coneTor [pairCone a] q).obj P ≅ Q.tensor.obj ((coneTor [pairCone a] q).obj S) :=
    (coneTor [pairCone a] q).mapIso e₂.symm ≪≫
      coneTorCommuteIso (fun v hv => vertexCommuteTensor (h4 v hv)) q S
  have h5 : HasPaddedDim 0 ((coneTor [pairCone a] q).obj S) :=
    hasPaddedDim_coneTor_one_set (ite_eq_left rfl) (ite_eq_right hne.symm) q
  have h6 := h5.coneTor_tensor hl (h r)
  rw [zero_add] at h6
  refine IsPaddedBounded.mono h6 fun c => ?_
  rw [← letterDim_coneTor_killEnds h1, ← letterDim_congr ((coneTor l r).mapIso e₁),
    letterDim_coneTor_killEnds h1, letterDim_congr ((coneTor l r).mapIso e₃)]

end EndPlacement

end TopComb.GraphAsymptotics
