module

public import TopComb.Morse.AlgebraicDecomposition

@[expose] public section

/-!
# Algebraic Morse theory for cochain complexes

For a cochain complex of free modules on a graded poset the differential `δ` raises the order, and
the pair `(a, M.up a)` of a matching `M` is used in the other direction: the coefficient of `M.up a`
in `δ a` is a unit. This is the theory of `TopComb.Morse.AlgebraicComplex` for the order dual and
the dual matching `PosetMatching.dual`, whose acyclicity is equivalent to that of `M`. The
statements of this module are in terms of `M` itself: the weight of the pair `b > a` is the
coefficient of `b` in `δ a`, and the coefficient of `t` in the Morse codifferential of `s` is the
sum of the weights of the alternating paths *from `t` down to `s`*.

## Main definitions

* `PosetMatching.dual`: the matching with the same pairs on the order dual.
* `PosetMatching.IsCoMorse`: the condition on a matching for a codifferential.
* `PosetMatching.coMorseDifferential`, `PosetMatching.IsCoMorse.morseComplex`: the Morse complex
  of a cochain complex.

## Main results

* `PosetMatching.IsCoMorse.of_isAcyclic`: acyclic matchings with unit weights and finitely many
  lower elements in each degree satisfy the condition.
* `PosetMatching.IsCoMorse.morseDifferential_apply`: the path formula.
* `PosetMatching.IsCoMorse.homotopyEquiv`, `PosetMatching.IsCoMorse.isoBiprod`: the main theorem.
-/

open CategoryTheory CategoryTheory.Limits Finsupp Module OrderDual

universe u v

namespace TopComb

/-! ### Change of the index set -/

namespace AlgebraicMorse

variable {R : Type v} [CommRing R] {I : Type*} {P Q : Type u} {c : ComplexShape I} {deg : P → I}
  {deg' : Q → I}

/-- The endomorphism of the free module on `Q` that corresponds to `d` under the bijection `e`. -/
noncomputable def reindex (e : P ≃ Q) (d : Module.End R (P →₀ R)) : Module.End R (Q →₀ R) :=
  Finsupp.lmapDomain R R e ∘ₗ d ∘ₗ Finsupp.lmapDomain R R e.symm

@[simp] theorem weight_reindex (e : P ≃ Q) (d : Module.End R (P →₀ R)) (x y : Q) :
    weight (reindex e d) x y = weight d (e.symm x) (e.symm y) := by
  rw [weight, reindex, LinearMap.comp_apply, LinearMap.comp_apply, lmapDomain_apply,
    lmapDomain_apply, mapDomain_single, weight]
  conv_lhs => rw [← e.apply_symm_apply y]
  exact mapDomain_apply_of_injective e.injective _ _

theorem lmapDomain_symm_comp (e : P ≃ Q) :
    Finsupp.lmapDomain R R e.symm ∘ₗ Finsupp.lmapDomain R R e = LinearMap.id := by
  refine Finsupp.lhom_ext fun x r => ?_
  simp [mapDomain_single]

theorem reindex_comp (e : P ≃ Q) (d d' : Module.End R (P →₀ R)) :
    reindex e d ∘ₗ reindex e d' = reindex e (d ∘ₗ d') := by
  refine LinearMap.ext fun v => ?_
  have h := LinearMap.congr_fun (lmapDomain_symm_comp (R := R) e)
    (d' (Finsupp.lmapDomain R R e.symm v))
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
  simp only [reindex, LinearMap.comp_apply, h]

theorem reindex_symm_reindex (e : P ≃ Q) (d : Module.End R (P →₀ R)) :
    reindex e.symm (reindex e d) = d :=
  ext_weight fun x y => by simp

theorem isDifferential_reindex {d : Module.End R (P →₀ R)} (hd : IsDifferential c deg d) (e : P ≃ Q)
    (he : ∀ x, deg' (e x) = deg x) : IsDifferential c deg' (reindex e d) where
  comp_self := by
    rw [reindex_comp, hd.comp_self, reindex, LinearMap.zero_comp, LinearMap.comp_zero]
  rel x y h := by
    rw [weight_reindex] at h
    have := hd.rel _ _ h
    rwa [← he, ← he, e.apply_symm_apply, e.apply_symm_apply] at this

theorem deg_lmapDomain (e : P ≃ Q) (he : ∀ x, deg' (e x) = deg x) (x : P) (y : Q)
    (h : weight (Finsupp.lmapDomain R R e) x y ≠ 0) : deg' y = deg x := by
  classical
  rw [weight, lmapDomain_apply, mapDomain_single, single_apply] at h
  rw [← (ite_ne_right_iff.mp h).1, he]

/-- Corresponding differentials on the free modules on two graded sets have isomorphic complexes. -/
noncomputable def freeComplexIsoReindex {d : Module.End R (P →₀ R)} (hd : IsDifferential c deg d)
    (e : P ≃ Q) (he : ∀ x, deg' (e x) = deg x) :
    freeComplex c deg d hd ≅
      freeComplex c deg' (reindex e d) (isDifferential_reindex hd e he) :=
  have he' : ∀ y, deg (e.symm y) = deg' y := fun y => by rw [← he, e.apply_symm_apply]
  have h₁ : reindex e d ∘ₗ Finsupp.lmapDomain R R e = Finsupp.lmapDomain R R e ∘ₗ d := by
    rw [reindex, LinearMap.comp_assoc, LinearMap.comp_assoc, lmapDomain_symm_comp,
      LinearMap.comp_id]
  have h₂ : d ∘ₗ Finsupp.lmapDomain R R e.symm =
      Finsupp.lmapDomain R R e.symm ∘ₗ reindex e d := by
    rw [reindex, ← LinearMap.comp_assoc, lmapDomain_symm_comp, LinearMap.id_comp]
  { hom := freeComplexMap hd _ (Finsupp.lmapDomain R R e) (deg_lmapDomain e he) h₁
    inv := freeComplexMap _ hd (Finsupp.lmapDomain R R e.symm) (deg_lmapDomain e.symm he') h₂
    hom_inv_id := (freeComplexMap_comp hd _ hd _ _ _ _ deg_eq_of_weight_id
      (by rw [LinearMap.comp_id, LinearMap.id_comp]) (lmapDomain_symm_comp e)).trans
        (freeComplexMap_id hd deg_eq_of_weight_id)
    inv_hom_id := (freeComplexMap_comp _ hd _ _ _ _ _ deg_eq_of_weight_id
      (by rw [LinearMap.comp_id, LinearMap.id_comp]) (lmapDomain_symm_comp e.symm)).trans
        (freeComplexMap_id _ deg_eq_of_weight_id) }

end AlgebraicMorse

open AlgebraicMorse

namespace PosetMatching

variable {P : Type u} [PartialOrder P] (M : PosetMatching P)

/-! ### The dual matching -/

/-- The matching with the same pairs on the order dual. Its lower elements are the upper elements of
`M`. -/
noncomputable def dual : PosetMatching Pᵒᵈ where
  lower := {x | ofDual x ∈ M.upper}
  up x := toDual (M.down (ofDual x))
  covBy_up x hx := by
    have hx : ofDual x ∈ M.upper := hx
    have h := M.covBy_up (M.down_mem_lower hx)
    rw [M.up_down hx] at h
    exact h.toDual
  up_notMem x hx := M.notMem_upper_of_mem_lower (M.down_mem_lower (b := ofDual x) hx)
  injOn_up x hx y hy h := by
    have hx : ofDual x ∈ M.upper := hx
    have hy : ofDual y ∈ M.upper := hy
    have h' := congrArg M.up (toDual.injective h)
    rw [M.up_down hx, M.up_down hy] at h'
    exact ofDual.injective h'
  up_of_notMem x hx := by
    classical
    have hx : ofDual x ∉ M.upper := hx
    exact congrArg toDual (dite_eq_right hx)

theorem mem_lower_dual {x : Pᵒᵈ} : x ∈ M.dual.lower ↔ ofDual x ∈ M.upper := Iff.rfl

theorem dual_up (x : Pᵒᵈ) : M.dual.up x = toDual (M.down (ofDual x)) := rfl

theorem dual_up_up {a : P} (ha : a ∈ M.lower) : M.dual.up (toDual (M.up a)) = toDual a := by
  rw [dual_up, ofDual_toDual, M.down_up ha]

theorem mem_upper_dual {x : Pᵒᵈ} : x ∈ M.dual.upper ↔ ofDual x ∈ M.lower := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact M.down_mem_lower (M.mem_lower_dual.mp hy)
  · intro hx
    exact ⟨toDual (M.up (ofDual x)), M.mem_lower_dual.mpr (up_mem_upper (M := M) hx),
      M.dual_up_up hx⟩

theorem mem_critical_dual {x : Pᵒᵈ} : x ∈ M.dual.critical ↔ ofDual x ∈ M.critical := by
  rw [mem_critical, mem_critical, mem_upper_dual, mem_lower_dual, and_comm]

/-- The critical elements of the dual matching are those of `M`. -/
def dualCriticalEquiv : M.dual.critical ≃ M.critical :=
  ofDual.subtypeEquiv fun _ => M.mem_critical_dual

@[simp] theorem coe_dualCriticalEquiv (s : M.dual.critical) :
    (M.dualCriticalEquiv s : P) = ofDual (s : Pᵒᵈ) := rfl

@[simp] theorem coe_dualCriticalEquiv_symm (s : M.critical) :
    (M.dualCriticalEquiv.symm s : Pᵒᵈ) = toDual (s : P) := rfl

/-- A step of the dual matching is a step of `M` between the partners, in the other direction. -/
theorem dual_step {x y : Pᵒᵈ} (h : M.dual.Step x y) :
    M.Step (M.down (ofDual y)) (M.down (ofDual x)) := by
  obtain ⟨hx, hy, hne, hlt⟩ := h
  rw [mem_lower_dual] at hx hy
  refine ⟨M.down_mem_lower hy, M.down_mem_lower hx, fun e => hne ?_, ?_⟩
  · have := congrArg M.up e
    rw [M.up_down hx, M.up_down hy] at this
    exact ofDual.injective this.symm
  · rw [M.up_down hx]
    exact toDual_lt.mp hlt

theorem IsAcyclic.dual {M : PosetMatching P} (hM : M.IsAcyclic) : M.dual.IsAcyclic := by
  intro x hx
  refine hM (M.down (ofDual x)) ?_
  have h := Relation.TransGen.lift (r := M.dual.Step) (p := Function.swap M.Step)
    (fun y => M.down (ofDual y)) (fun _ _ h => M.dual_step h) _ _ hx
  exact Relation.transGen_swap.mp h

/-! ### Codifferentials -/

variable {R : Type v} [CommRing R] {I : Type*} {c : ComplexShape I} {deg : P → I}
  (δ : Module.End R (P →₀ R))

/-- The condition on a matching for an endomorphism `δ` that raises the order: the dual matching is
Morse for `δ`. See `IsCoMorse.of_isAcyclic`. -/
def IsCoMorse : Prop := M.dual.IsMorse (reindex toDual δ)

variable {M δ}

omit [PartialOrder P] in
theorem isDifferential_toDual (hδ : IsDifferential c deg δ) :
    IsDifferential c (deg ∘ ofDual) (reindex toDual δ) :=
  isDifferential_reindex hδ toDual fun _ => rfl

/-- **Acyclic matchings for cochain complexes.** Let `δ` be a differential on the free module on the
graded poset `P` that raises the order, and let `M` be an acyclic matching on `P` such that the
coefficient of `M.up a` in `δ a` is a unit for each lower element `a`. If there are only finitely
many lower elements in each degree, then the condition is satisfied. -/
theorem IsCoMorse.of_isAcyclic (hδ : IsDifferential c deg δ) (hM : M.IsAcyclic)
    (hlt : ∀ x y, weight δ x y ≠ 0 → x < y) (hu : ∀ a ∈ M.lower, IsUnit (weight δ a (M.up a)))
    (hfin : ∀ i, {a ∈ M.lower | deg a = i}.Finite) : M.IsCoMorse δ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · refine ⟨fun a _ => isUnit_of_subsingleton _, ⟨fun a => ⟨_, fun b h => ?_⟩⟩⟩
    exact (h.2.2.2 (Subsingleton.elim _ _)).elim
  · refine IsMorse.of_isAcyclic (isDifferential_toDual hδ) hM.dual ?_ ?_ ?_
    · intro x y h
      rw [weight_reindex] at h
      exact ofDual_lt_ofDual.mp (hlt _ _ h)
    · intro x hx
      rw [mem_lower_dual] at hx
      rw [weight_reindex]
      have := hu _ (M.down_mem_lower hx)
      rwa [M.up_down hx] at this
    · intro i
      have hinj : Set.InjOn M.down M.upper := fun x hx y hy h => by
        have := congrArg M.up h
        rwa [M.up_down hx, M.up_down hy] at this
      refine Set.Finite.of_finite_image (f := fun x : Pᵒᵈ => M.down (ofDual x))
        ((hfin (c.prev i)).subset ?_) fun x hx y hy h =>
          ofDual.injective (hinj (M.mem_lower_dual.mp hx.1) (M.mem_lower_dual.mp hy.1) h)
      rintro _ ⟨x, ⟨hx, hxi⟩, rfl⟩
      rw [mem_lower_dual] at hx
      refine ⟨M.down_mem_lower hx, ?_⟩
      have h := (hu _ (M.down_mem_lower hx)).ne_zero
      rw [M.up_down hx] at h
      rw [← hxi]
      exact (c.prev_eq' (hδ.rel _ _ h)).symm

/-! ### Reversing alternating paths -/

theorem isAlternatingPath_dual (w : P → P → R) {s t : P} {l : List P} (hl : ∀ b ∈ l, b ∈ M.upper) :
    M.dual.IsAlternatingPath (fun x y => w (ofDual x) (ofDual y)) (toDual s) (l.map toDual)
      (toDual t) ↔ M.IsAlternatingPath (fun x y => w y x) t (l.map M.down).reverse s := by
  have hinj : ∀ x ∈ l, ∀ y ∈ l, M.down x = M.down y → x = y := fun x hx y hy h => by
    have := congrArg M.up h
    rwa [M.up_down (hl x hx), M.up_down (hl y hy)] at this
  have hup : (l.map M.down).map M.up = l := by
    rw [List.map_map]
    exact (List.map_congr_left fun b hb => M.up_down (hl b hb)).trans (List.map_id l)
  have h1 : ∀ a ∈ l.map toDual, a ∈ M.dual.lower := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact M.mem_lower_dual.mpr (hl b hb)
  have h2 : ∀ a ∈ (l.map M.down).reverse, a ∈ M.lower := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    exact M.down_mem_lower (hl b hb)
  have h3 : (l.map toDual).Nodup ↔ (l.map M.down).reverse.Nodup := by
    rw [List.nodup_reverse, List.nodup_map_iff toDual.injective]
    exact ⟨fun h => h.map_on hinj, fun h => h.of_map⟩
  rw [IsAlternatingPath, IsAlternatingPath, iff_true_intro h1, iff_true_intro h2, h3,
    List.map_reverse, hup]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have e1 : t :: l.reverse = (l ++ [t]).reverse := by simp
  have e2 : (l.map M.down).reverse ++ [s] = (s :: l.map M.down).reverse := by simp
  have e3 : toDual s :: (l.map toDual).map M.dual.up = (s :: l.map M.down).map toDual := by
    rw [List.map_cons, List.map_map, List.map_map]
    rfl
  have e4 : l.map toDual ++ [toDual t] = (l ++ [t]).map toDual := by simp
  rw [e1, e2, List.forall₂_reverse_iff, e3, e4, List.forall₂_map_left_iff,
    List.forall₂_map_right_iff]
  exact ⟨fun h => h.flip, fun h => h.flip⟩

theorem pathWeight_dual (w : P → P → R) {s t : P} {l : List P} (hl : ∀ b ∈ l, b ∈ M.upper) :
    M.dual.pathWeight (fun x y => w (ofDual x) (ofDual y)) (toDual s) (l.map toDual) (toDual t) =
      M.pathWeight (fun x y => w y x) t (l.map M.down).reverse s := by
  have hup : (l.map M.down).map M.up = l := by
    rw [List.map_map]
    exact (List.map_congr_left fun b hb => M.up_down (hl b hb)).trans (List.map_id l)
  have e1 : t :: l.reverse = (l ++ [t]).reverse := by simp
  have e2 : (l.map M.down).reverse ++ [s] = (s :: l.map M.down).reverse := by simp
  have e3 : toDual s :: (l.map toDual).map M.dual.up = (s :: l.map M.down).map toDual := by
    rw [List.map_cons, List.map_map, List.map_map]
    rfl
  have e4 : l.map toDual ++ [toDual t] = (l ++ [t]).map toDual := by simp
  rw [pathWeight, pathWeight, List.map_reverse, hup, e1, e2, e3, e4,
    ← List.reverse_zipWith (by simp), List.prod_reverse, List.map_reverse, List.prod_reverse,
    List.zipWith_map, List.zipWith_comm (f := fun x y => w y x), List.length_reverse,
    List.length_map, List.length_map, List.map_map, List.map_map]
  congr 3
  refine List.map_congr_left fun b hb => ?_
  simp only [Function.comp_apply, dual_up, ofDual_toDual, M.up_down (hl b hb)]

/-- The sum of the weights of the alternating paths of the dual matching. -/
theorem finsum_pathWeight_dual (w : P → P → R) (s t : P) :
    ∑ᶠ l ∈ {l | M.dual.IsAlternatingPath (fun x y => w (ofDual x) (ofDual y)) (toDual s) l
        (toDual t)},
      M.dual.pathWeight (fun x y => w (ofDual x) (ofDual y)) (toDual s) l (toDual t) =
    ∑ᶠ l ∈ {l | M.IsAlternatingPath (fun x y => w y x) t l s},
      M.pathWeight (fun x y => w y x) t l s := by
  have hback : ∀ l : List P, (∀ a ∈ l, a ∈ M.lower) →
      ((l.map M.up).reverse.map M.down).reverse = l :=
    fun l hl => by
      rw [List.map_reverse, List.reverse_reverse, List.map_map]
      exact (List.map_congr_left fun a ha => M.down_up (hl a ha)).trans (List.map_id l)
  have hupper : ∀ l : List P, (∀ a ∈ l, a ∈ M.lower) → ∀ b ∈ (l.map M.up).reverse, b ∈ M.upper :=
    fun l hl b hb => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
      exact up_mem_upper (hl a ha)
  symm
  refine finsum_mem_eq_of_bijOn (fun l => (l.map M.up).reverse.map toDual) ⟨?_, ?_, ?_⟩ ?_
  · intro l hl
    refine (isAlternatingPath_dual w (hupper l hl.1)).mpr ?_
    rw [hback l hl.1]
    exact hl
  · intro l hl l' hl' h
    have h' := List.map_injective_iff.mpr toDual.injective h
    rw [← hback l hl.1, h', hback l' hl'.1]
  · intro l hl
    have hl1 : ∀ b ∈ l.map ofDual, b ∈ M.upper := fun b hb => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      exact M.mem_lower_dual.mp (hl.1 x hx)
    have hl2 : (l.map ofDual).map toDual = l := by
      rw [List.map_map]
      exact List.map_id l
    refine ⟨((l.map ofDual).map M.down).reverse, ?_, ?_⟩
    · refine (isAlternatingPath_dual w hl1).mp ?_
      rw [hl2]
      exact hl
    · have h : ((l.map ofDual).map M.down).map M.up = l.map ofDual := by
        rw [List.map_map]
        exact (List.map_congr_left fun b hb => M.up_down (hl1 b hb)).trans (List.map_id _)
      have h' : (((l.map ofDual).map M.down).reverse.map M.up).reverse = l.map ofDual := by
        rw [List.map_reverse, h, List.reverse_reverse]
      change List.map toDual (List.map M.up _).reverse = l
      rw [h', hl2]
  · intro l hl
    rw [pathWeight_dual w (hupper l hl.1), hback l hl.1]

/-! ### The Morse complex of a cochain complex -/

variable (M δ) in
/-- The Morse codifferential on the free module on the critical elements; see
`IsCoMorse.morseDifferential_apply`. -/
noncomputable def coMorseDifferential : Module.End R (M.critical →₀ R) :=
  reindex M.dualCriticalEquiv (M.dual.morseDifferential (reindex toDual δ))

namespace IsCoMorse

variable (hM : M.IsCoMorse δ)
include hM

/-- **The Morse codifferential as a sum over alternating paths.** The coefficient of `t` in the
Morse codifferential of the critical element `s` is the sum of the weights of all alternating paths
from `t` down to `s`. Here the weight of a pair `b > a` is the coefficient of `b` in `δ a`. -/
theorem morseDifferential_apply (s t : M.critical) :
    weight (M.coMorseDifferential δ) s t =
      ∑ᶠ l ∈ {l | M.IsAlternatingPath (fun b a => weight δ a b) (t : P) l s},
        M.pathWeight (fun b a => weight δ a b) t l s := by
  rw [coMorseDifferential, weight_reindex, IsMorse.morseDifferential_apply hM,
    ← finsum_pathWeight_dual (weight δ)]
  have h : weight (reindex toDual δ) = fun x y => weight δ (ofDual x) (ofDual y) :=
    funext fun x => funext fun y => weight_reindex _ _ _ _
  rw [h]
  rfl

/-- There are only finitely many alternating paths between two critical elements. -/
theorem finite_isAlternatingPath (s t : M.critical) :
    {l | M.IsAlternatingPath (fun b a => weight δ a b) (t : P) l s}.Finite := by
  have h := IsMorse.finite_isAlternatingPath hM (M.dualCriticalEquiv.symm s).2
    (M.dualCriticalEquiv.symm t).2
  have h' : weight (reindex toDual δ) = fun x y => weight δ (ofDual x) (ofDual y) :=
    funext fun x => funext fun y => weight_reindex _ _ _ _
  rw [h'] at h
  refine (h.image fun l => ((l.map ofDual).map M.down).reverse).subset ?_
  intro l hl
  have hup : ∀ b ∈ (l.map M.up).reverse, b ∈ M.upper := fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
    exact up_mem_upper (hl.1 a ha)
  have hback : ((l.map M.up).reverse.map M.down).reverse = l := by
    rw [List.map_reverse, List.reverse_reverse, List.map_map]
    exact (List.map_congr_left fun a ha => M.down_up (hl.1 a ha)).trans (List.map_id l)
  refine ⟨(l.map M.up).reverse.map toDual, ?_, ?_⟩
  · refine (isAlternatingPath_dual (weight δ) hup).mpr ?_
    rw [hback]
    exact hl
  · have : ((l.map M.up).reverse.map toDual).map ofDual = (l.map M.up).reverse := by
      rw [List.map_map]
      exact List.map_id _
    change (List.map M.down (List.map ofDual (List.map toDual _))).reverse = l
    rw [this, hback]

variable (hδ : IsDifferential c deg δ)
include hδ

theorem isDifferential_morseDifferential :
    IsDifferential c (fun s : M.critical => deg s) (M.coMorseDifferential δ) :=
  isDifferential_reindex (IsMorse.isDifferential_morseDifferential hM (isDifferential_toDual hδ))
    M.dualCriticalEquiv fun _ => rfl

/-- **The Morse complex of a cochain complex**: in degree `i` it is the free module on the critical
elements of degree `i`, with the Morse codifferential. -/
noncomputable def morseComplex : HomologicalComplex (ModuleCat.{max u v} R) c :=
  freeComplex c (fun s : M.critical => deg s) (M.coMorseDifferential δ)
    (hM.isDifferential_morseDifferential hδ)

/-- The differential of the Morse complex: the coefficient of `t` in the image of `s` is the sum of
the weights of all alternating paths from `t` down to `s`. -/
theorem morseComplex_d_apply {i j : I} (s : {s : M.critical // deg s = i})
    (t : {t : M.critical // deg t = j}) :
    (show {t : M.critical // deg t = j} →₀ R from
      ((hM.morseComplex hδ).d i j).hom (single s (1 : R))) t =
        ∑ᶠ l ∈ {l | M.IsAlternatingPath (fun b a => weight δ a b) (t : P) l s},
          M.pathWeight (fun b a => weight δ a b) t l s := by
  rw [← hM.morseDifferential_apply]
  exact weight_component _ s t

/-- The Morse complex is that of the dual matching. -/
noncomputable def morseComplexIso :
    IsMorse.morseComplex hM (isDifferential_toDual hδ) ≅ hM.morseComplex hδ :=
  freeComplexIsoReindex (deg := fun s : M.dual.critical => (deg ∘ ofDual) (s : Pᵒᵈ))
    (deg' := fun s : M.critical => deg s)
    (IsMorse.isDifferential_morseDifferential hM (isDifferential_toDual hδ))
    M.dualCriticalEquiv fun _ => rfl

/-- **The main theorem of algebraic Morse theory for cochain complexes**, as a homotopy equivalence.
-/
noncomputable def homotopyEquiv :
    HomotopyEquiv (freeComplex c deg δ hδ) (hM.morseComplex hδ) :=
  (HomotopyEquiv.ofIso (freeComplexIsoReindex hδ toDual fun _ => rfl)).trans
    ((IsMorse.homotopyEquiv hM (isDifferential_toDual hδ)).trans
      (HomotopyEquiv.ofIso (hM.morseComplexIso hδ)))

/-- **The main theorem of algebraic Morse theory for cochain complexes**: the complex of `δ` is the
direct sum of the Morse complex and the pair complex, which is a direct sum of complexes
`R --𝟙--> R` by `isColimitPairCofan`. -/
noncomputable def isoBiprod
    (hrel : ∀ b ∈ M.dual.lower, c.Rel ((deg ∘ ofDual) (M.dual.up b)) ((deg ∘ ofDual) b)) :
    freeComplex c deg δ hδ ≅ hM.morseComplex hδ ⊞ M.dual.pairComplex R c (deg ∘ ofDual) hrel :=
  freeComplexIsoReindex hδ toDual (fun _ => rfl) ≪≫
    IsMorse.isoBiprod hM (isDifferential_toDual hδ) hrel ≪≫
      biprod.mapIso (hM.morseComplexIso hδ) (Iso.refl _)

/-- The cohomology of the complex of `δ` is that of the Morse complex. -/
noncomputable def homologyIso (i : I) :
    (freeComplex c deg δ hδ).homology i ≅ (hM.morseComplex hδ).homology i :=
  (hM.homotopyEquiv hδ).toHomologyIso i

/-- If there are no critical elements of degree `i`, then the cohomology in degree `i` is zero. -/
theorem isZero_homology {i : I} (h : ∀ s ∈ M.critical, deg s ≠ i) :
    IsZero ((freeComplex c deg δ hδ).homology i) := by
  refine IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂ _ ?_) (hM.homologyIso hδ i)
  have : Subsingleton ({s : M.critical // deg s = i} →₀ R) := by
    have : IsEmpty {s : M.critical // deg s = i} := ⟨fun s => h _ s.1.2 s.2⟩
    infer_instance
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R ({s : M.critical // deg s = i} →₀ R))

omit hM hδ in
/-- The main theorem for complexes with bases, for matchings of the cochain type. -/
noncomputable def homotopyEquivOfBasis (K : HomologicalComplex (ModuleCat.{max u v} R) c)
    (b : ∀ i, Basis {x // deg x = i} R (K.X i)) (hM : M.IsCoMorse (totalDifferential K b)) :
    HomotopyEquiv K (hM.morseComplex (isDifferential_totalDifferential K b)) :=
  (HomotopyEquiv.ofIso (isoFreeComplex K b)).trans (hM.homotopyEquiv _)

end IsCoMorse

end PosetMatching

end TopComb
