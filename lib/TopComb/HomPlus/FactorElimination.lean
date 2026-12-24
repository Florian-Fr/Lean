module

public import TopComb.HomPlus.SupportCochains

/-!
# Elimination of a factor in the cochains with a fixed support

Let `L` be a complex of joins of simplices, `S` a set of factors and `v ∈ S`. This file compares the
functions on the cells of `L` with support `S` with the functions on cells with support `S ∖ {v}` in
two cases. The statements are for the coboundaries `JoinComplex.suppCob`, without degrees.

* The fibre over each cell `θ` with support `S ∖ {v}` is a simplex or empty
  (`JoinComplex.FlagAt`). Then the insertion of one element in the factor `v` is an isomorphism on
  cohomology, from the complex `L.extendable v` of the cells with nonempty fibre:
  `JoinComplex.exists_eq_insertAt_add`, `JoinComplex.exists_eq_suppCob_of_insertAt`.
* The cells with support `S` are the products of the cells of a complex `K` with support `S ∖ {v}`
  and of all proper nonempty subsets of `W` in the factor `v` (`JoinComplex.SphereAt`). Then the
  cohomology is the sum of two copies of the cohomology for `K` and `S ∖ {v}`, given by the
  insertion of one element and by the insertion of the set `W ∖ {ω}`:
  `JoinComplex.exists_eq_insertAt_add_insertAt`, `JoinComplex.exists_eq_suppCob_of_insertAt_add`.

Both cases use a matching of the cells, given by an element that is added to the factor `v` or
removed from it.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.3.2,
  pp. 356–357.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

universe u

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {M : Type*} [AddCommGroup M]
  {L L' K : JoinComplex V W} {S : Finset V} {f g : (V → Finset W) → M} {η : V → Finset W} {v : V}

/-! ### Elimination of a factor with a simplex as fibre -/

section Fibre

/-- The functions that can be extended by a vertex in the factor `v`. -/
def extendable (L : JoinComplex V W) (v : V) : JoinComplex V W where
  carrier := {θ | ∃ w, Function.update θ v {w} ∈ L}
  lower' _ _ h := fun ⟨w, hw⟩ => ⟨w, L.lower (update_le_update_iff.2
    ⟨le_rfl, fun u _ => h u⟩) hw⟩

omit [Fintype V] [LinearOrder W] in
theorem mem_extendable {θ : V → Finset W} :
    θ ∈ L.extendable v ↔ ∃ w, Function.update θ v {w} ∈ L := Iff.rfl

omit [Fintype V] [LinearOrder W] in
theorem update_clear_singleton_le {w : W} (h : w ∈ η v) :
    Function.update (clear η v) v {w} ≤ η := by
  intro u
  rcases eq_or_ne u v with rfl | hne
  · rw [Function.update_self]
    exact singleton_subset_iff.2 h
  · rw [Function.update_of_ne hne]
    exact clear_le η v u

omit [LinearOrder W] in
theorem clear_mem_extendable (h : η ∈ L) (hv : v ∈ supp η) :
    clear η v ∈ L.extendable v := by
  obtain ⟨w, hw⟩ := mem_supp.1 hv
  exact ⟨w, L.lower (update_clear_singleton_le hw) h⟩

/-- The complex `L` is determined at the factor `v`, for the functions with support `S`, by the
functions with one element in the factor `v`. -/
def FlagAt (L : JoinComplex V W) (S : Finset V) (v : V) : Prop :=
  ∀ η : V → Finset W, supp η = S → (∀ w ∈ η v, Function.update (clear η v) v {w} ∈ L) → η ∈ L

variable (L v) in
open scoped Classical in
/-- A vertex by which a function can be extended. -/
def extVertex (ω : W) (θ : V → Finset W) : W := if h : θ ∈ L.extendable v then h.choose else ω

omit [Fintype V] [LinearOrder W] in
theorem update_extVertex_mem {ω : W} {θ : V → Finset W} (h : θ ∈ L.extendable v) :
    Function.update θ v {extVertex L v ω θ} ∈ L := by
  rw [extVertex, dite_eq_left h]
  exact h.choose_spec

omit [Fintype V] [LinearOrder W] in
theorem clear_update (η : V → Finset W) (B : Finset W) :
    clear (Function.update η v B) v = clear η v := by
  rw [clear, clear, Function.update_idem]

theorem supp_update_insert {w : W} (h : v ∈ supp η) :
    supp (Function.update η v (insert w (η v))) = supp η := by
  ext u
  rcases eq_or_ne u v with rfl | hne
  · simp only [mem_supp, Function.update_self, insert_nonempty, true_iff]
    exact mem_supp.1 h
  · rw [mem_supp, Function.update_of_ne hne, mem_supp]

omit [Fintype V] in
theorem eraseAt_update_insert {w : W} (h : w ∉ η v) :
    eraseAt (Function.update η v (insert w (η v))) v w = η := by
  rw [eraseAt, Function.update_self, erase_insert h, Function.update_idem, Function.update_eq_self]

/-- The matching for the factor `v`: the coboundary at the partner. -/
theorem suppCob_update_insert (hv : v ∈ S) (hflag : FlagAt L S v) (ω : W)
    (hη : η ∈ L ∧ supp η = S ∧ extVertex L v ω (clear η v) ∉ η v) (hc : ∀ j,
      (¬ (j ∈ L ∧ supp j = S ∧ extVertex L v ω (clear j v) ∉ j v) ∨
        size (clear j v) < size (clear η v)) → f j = 0) :
    suppCob L S f (Function.update η v (insert (extVertex L v ω (clear η v)) (η v))) =
      joinSign (Function.update η v (insert (extVertex L v ω (clear η v)) (η v))) v
        (extVertex L v ω (clear η v)) • f η := by
  set b := extVertex L v ω (clear η v) with hb
  set ζ := Function.update η v (insert b (η v)) with hζ
  have hvη : v ∈ supp η := hη.2.1 ▸ hv
  have hζS : supp ζ = S := (supp_update_insert hvη).trans hη.2.1
  have hζc : clear ζ v = clear η v := clear_update η _
  have hζv : ζ v = insert b (η v) := Function.update_self ..
  have hζL : ζ ∈ L := by
    refine hflag ζ hζS fun w hw => ?_
    rw [hζc]
    rw [hζv, mem_insert] at hw
    rcases hw with rfl | hw
    · exact update_extVertex_mem (clear_mem_extendable hη.1 hvη)
    · exact L.lower (update_clear_singleton_le hw) hη.1
  rw [suppCob_apply hζL hζS, sum_eq_single v, sum_eq_single b, eraseAt_update_insert hη.2.2]
  · intro w hw hwb
    rw [hc _ (Or.inl fun h => h.2.2 ?_), smul_zero]
    rw [clear_eraseAt_self, hζc, ← hb, eraseAt_self, hζv]
    exact mem_erase.2 ⟨hwb.symm, mem_insert_self _ _⟩
  · exact fun h => (h (hζv ▸ mem_insert_self _ _)).elim
  · intro u _ hu
    refine sum_eq_zero fun w hw => ?_
    rw [hc _ (Or.inr ?_), smul_zero]
    rw [clear_eraseAt hu, hζc]
    have : w ∈ clear η v u := by rwa [← hζc, clear_of_ne hu]
    have := size_eraseAt this
    omega
  · exact fun h => (h (mem_univ v)).elim

theorem joinSign_mul_self (η : V → Finset W) (v : V) (w : W) :
    joinSign η v w * joinSign η v w = 1 := by
  rw [joinSign, ← mul_pow]
  simp

/-- The sum of the signs for the condition to have one element. -/
theorem sum_sign_card_one (B : Finset W) :
    ∑ w ∈ B, (-1 : ℤ) ^ #{x ∈ B | x < w} * (if #(B.erase w) = 1 then 1 else 0) = 0 := by
  by_cases hB : #B = 2
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hB
    wlog h : x < y generalizing x y
    · rw [pair_comm]
      refine this y x hxy.symm (by rwa [pair_comm]) (lt_of_le_of_ne (not_lt.1 h) hxy.symm)
    rw [sum_pair hxy, card_erase_of_mem (by simp), card_erase_of_mem (by simp), hB]
    simp [filter_insert, filter_singleton, h, h.not_gt]
  · refine sum_eq_zero fun w hw => ?_
    rw [ite_eq_right, mul_zero]
    rw [card_erase_of_mem hw]
    have := card_pos.2 ⟨w, hw⟩
    omega

/-- The insertion of a factor with one element anticommutes with the coboundary. -/
theorem suppCob_insertAt_one (hv : v ∈ S) (hL : ∀ η ∈ L, supp η = S → clear η v ∈ L')
    {z : (V → Finset W) → M} (hz : Supported L' (S.erase v) z) :
    suppCob L S (insertAt L S v (#· = 1) 1 z) =
      -insertAt L S v (#· = 1) 1 (suppCob L' (S.erase v) z) := by
  refine (suppCob_insertAt (P := (#· = 1)) (by simp) (fun B hB => by rw [hB]) hv hL
    (fun η _ _ => sum_sign_card_one _) hz).trans ?_
  rw [pow_one, neg_smul, one_smul]

omit [LinearOrder W] in
theorem hL_extendable (hv : v ∈ S) (η : V → Finset W) (hη : η ∈ L) (hS : supp η = S) :
    clear η v ∈ L.extendable v := clear_mem_extendable hη (hS ▸ hv)

/-- The function on the cells with support `S ∖ {v}` given by the values for a chosen vertex in the
factor `v`. -/
def restrictAt (L : JoinComplex V W) (S : Finset V) (v : V) (ω : W) (f : (V → Finset W) → M) :
    (V → Finset W) → M :=
  cut (L.extendable v) (S.erase v) fun θ =>
    (-1 : ℤ) ^ sizeBefore θ v • f (Function.update θ v {extVertex L v ω θ})

omit [LinearOrder W] in
theorem supported_restrictAt {ω : W} (f : (V → Finset W) → M) :
    Supported (L.extendable v) (S.erase v) (restrictAt L S v ω f) := supported_cut _

/-- A function that vanishes on the partners, with a coboundary that vanishes on the partners, comes
from a function on the cells with support `S ∖ {v}`. -/
theorem eq_insertAt_restrictAt (hv : v ∈ S) (hflag : FlagAt L S v) (ω : W) (hf : Supported L S f)
    (hf₀ : ∀ a, (a ∈ L ∧ supp a = S ∧ extVertex L v ω (clear a v) ∉ a v) →
      f (Function.update a v (insert (extVertex L v ω (clear a v)) (a v))) = 0)
    (hf₁ : ∀ a, (a ∈ L ∧ supp a = S ∧ extVertex L v ω (clear a v) ∉ a v) →
      suppCob L S f (Function.update a v (insert (extVertex L v ω (clear a v)) (a v))) = 0) :
    f = insertAt L S v (#· = 1) 1 (restrictAt L S v ω f) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_matching (suppCob L S)
    (fun η => η ∈ L ∧ supp η = S ∧ extVertex L v ω (clear η v) ∉ η v)
    (fun η => Function.update η v (insert (extVertex L v ω (clear η v)) (η v)))
    (fun η => size (clear η v)) (fun η => joinSign _ v (extVertex L v ω (clear η v)))
    (fun _ => joinSign_mul_self _ _ _) (fun a ha c hc => suppCob_update_insert hv hflag ω ha hc)
    (fun η hη => ?_) fun a ha => ?_
  · by_cases h : η ∈ L ∧ supp η = S
    swap
    · rw [Pi.sub_apply, hf η h, supported_insertAt _ _ _ η h, sub_zero]
    have hb : extVertex L v ω (clear η v) ∈ η v := by
      by_contra hb
      exact hη ⟨h.1, h.2, hb⟩
    rw [Pi.sub_apply]
    by_cases h1 : #(η v) = 1
    · obtain ⟨w, hw⟩ := card_eq_one.1 h1
      have hwb : extVertex L v ω (clear η v) = w := mem_singleton.1 (hw ▸ hb)
      have hcs : supp (clear η v) = S.erase v := by rw [supp_clear, h.2]
      rw [insertAt_apply _ h.1 h.2 h1, restrictAt, cut_of_mem (hL_extendable hv η h.1 h.2) hcs,
        hwb, smul_smul, one_mul, ← hw]
      have : Function.update (clear η v) v (η v) = η := by
        rw [clear, Function.update_idem, Function.update_eq_self]
      rw [this]
      have hsb : sizeBefore (clear η v) v = sizeBefore η v :=
        sum_congr rfl fun u hu => by rw [clear_of_ne (mem_filter.1 hu).2.ne]
      rw [hsb, ← mul_pow]
      simp
    · rw [insertAt_of_not _ h1, sub_zero]
      set b := extVertex L v ω (clear η v) with hbdef
      let a := eraseAt η v b
      have hac : clear a v = clear η v := clear_eraseAt_self η b
      have hav : a v = (η v).erase b := eraseAt_self η v b
      have hne : (a v).Nonempty := by
        rw [hav, ← card_pos, card_erase_of_mem hb]
        have := card_pos.2 ⟨b, hb⟩
        omega
      have haS : supp a = S := by
        rw [← h.2]
        refine subset_antisymm (supp_eraseAt_subset _ _ _) fun u hu => ?_
        rcases eq_or_ne u v with rfl | hne'
        · exact mem_supp.2 hne
        · refine mem_supp.2 (?_ : (eraseAt η v b u).Nonempty)
          rwa [eraseAt_of_ne hne', ← mem_supp]
      have ha : Function.update a v (insert b (a v)) = η := by
        rw [hav, insert_erase hb]
        exact (Function.update_idem ..).trans (Function.update_eq_self v η)
      have := hf₀ a ⟨L.lower (eraseAt_le _ _ _) h.1, haS, by
        rw [hac, hav]
        exact notMem_erase _ _⟩
      rw [hac] at this
      exact (congrArg f ha).symm.trans this
  · have hup : ¬ #(Function.update a v (insert (extVertex L v ω (clear a v)) (a v)) v) = 1 := by
      rw [Function.update_self, card_insert_of_notMem ha.2.2]
      have := (mem_supp.1 (ha.2.1.symm ▸ hv : v ∈ supp a)).card_pos
      omega
    rw [map_sub, Pi.sub_apply, hf₁ a ha, suppCob_insertAt_one hv (hL_extendable hv)
      (supported_restrictAt f), Pi.neg_apply, insertAt_of_not _ hup, neg_zero, sub_zero]

/-- **Elimination of a factor**, first part: every cocycle on the cells with support `S` is
cohomologous to the insertion of a function on the cells with support `S ∖ {v}`. -/
theorem exists_eq_insertAt_add (hv : v ∈ S) (hflag : FlagAt L S v) (ω : W) (hf : Supported L S f)
    (hd : suppCob L S f = 0) : ∃ z g : (V → Finset W) → M,
      Supported (L.extendable v) (S.erase v) z ∧ Supported L S g ∧
        f = insertAt L S v (#· = 1) 1 z + suppCob L S g := by
  obtain ⟨g, hg, h⟩ := exists_sub_eq_zero_of_matching (suppCob L S)
    (fun η => η ∈ L ∧ supp η = S ∧ extVertex L v ω (clear η v) ∉ η v)
    (fun η => Function.update η v (insert (extVertex L v ω (clear η v)) (η v)))
    (fun η => size (clear η v)) (fun η => joinSign _ v (extVertex L v ω (clear η v)))
    (fun _ => joinSign_mul_self _ _ _) (fun a ha c hc => suppCob_update_insert hv hflag ω ha hc) f
  have hgS : Supported L S g := fun η hη => hg η fun h => hη ⟨h.1, h.2.1⟩
  refine ⟨_, g, supported_cut _, hgS, sub_eq_iff_eq_add.1 (eq_insertAt_restrictAt hv hflag ω
    (hf.sub (supported_suppCob g)) h fun a _ => ?_)⟩
  rw [map_sub, hd, suppCob_suppCob hgS, sub_zero, Pi.zero_apply]

omit [LinearOrder W] in
theorem insertAt_injective (hv : v ∈ S) {z : (V → Finset W) → M}
    (hz : Supported (L.extendable v) (S.erase v) z)
    (h : insertAt L S v (#· = 1) 1 z = 0) : z = 0 := by
  funext θ
  by_cases hθ : θ ∈ L.extendable v ∧ supp θ = S.erase v
  swap
  · exact hz θ hθ
  obtain ⟨w, hw⟩ := hθ.1
  have hθv : θ v = ∅ := by
    rw [← not_nonempty_iff_eq_empty, ← mem_supp, hθ.2]
    exact notMem_erase _ _
  have hS : supp (Function.update θ v {w}) = S := by
    ext u
    rcases eq_or_ne u v with rfl | hne
    · simp [hv]
    · rw [mem_supp, Function.update_of_ne hne, ← mem_supp, hθ.2, mem_erase]
      simp [hne]
  have := congrFun h (Function.update θ v {w})
  rw [insertAt_apply _ hw hS (by simp), clear_update, clear, ← hθv, Function.update_eq_self,
    Pi.zero_apply] at this
  have h' := congrArg (fun m => (-1 : ℤ) ^ (1 * sizeBefore (Function.update θ v {w}) v) • m) this
  rwa [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, smul_zero] at h'

/-- **Elimination of a factor**, second part: a function on the cells with support `S ∖ {v}` is a
coboundary if its insertion is one. -/
theorem exists_eq_suppCob_of_insertAt (hv : v ∈ S) (hflag : FlagAt L S v) (ω : W)
    {z : (V → Finset W) → M} (hz : Supported (L.extendable v) (S.erase v) z)
    (hg : Supported L S g) (h : insertAt L S v (#· = 1) 1 z = suppCob L S g) :
    ∃ z', Supported (L.extendable v) (S.erase v) z' ∧
      z = suppCob (L.extendable v) (S.erase v) z' := by
  obtain ⟨g', hg', h'⟩ := exists_sub_eq_zero_of_matching (suppCob L S)
    (fun η => η ∈ L ∧ supp η = S ∧ extVertex L v ω (clear η v) ∉ η v)
    (fun η => Function.update η v (insert (extVertex L v ω (clear η v)) (η v)))
    (fun η => size (clear η v)) (fun η => joinSign _ v (extVertex L v ω (clear η v)))
    (fun _ => joinSign_mul_self _ _ _) (fun a ha c hc => suppCob_update_insert hv hflag ω ha hc) g
  have hgS : Supported L S g' := fun η hη => hg' η fun h => hη ⟨h.1, h.2.1⟩
  have h₁ : suppCob L S (g - suppCob L S g') = insertAt L S v (#· = 1) 1 z := by
    rw [map_sub, suppCob_suppCob hgS, sub_zero, h]
  have h₂ := eq_insertAt_restrictAt hv hflag ω (hg.sub (supported_suppCob g')) h' fun a ha => by
    rw [h₁]
    refine insertAt_of_not _ ?_
    rw [Function.update_self, card_insert_of_notMem ha.2.2]
    have := (mem_supp.1 (ha.2.1.symm ▸ hv : v ∈ supp a)).card_pos
    omega
  set z' := restrictAt L S v ω (g - suppCob L S g')
  have hz' : Supported (L.extendable v) (S.erase v) z' := supported_cut _
  refine ⟨-z', hz'.neg, ?_⟩
  rw [h₂, suppCob_insertAt_one hv (hL_extendable hv) hz'] at h₁
  rw [map_neg, ← sub_eq_zero, sub_neg_eq_add]
  refine insertAt_injective hv (hz.add (supported_suppCob _)) ?_
  rw [map_add, ← h₁, neg_add_cancel]

end Fibre

/-! ### Elimination of an isolated factor with the boundary of a simplex as fibre -/

section Sphere

variable [Fintype W] {ω : W}

omit [LinearOrder V] [LinearOrder W] [Fintype W] in
theorem supp_update_nonempty [DecidableEq V] {θ : V → Finset W} (hv : v ∈ S)
    (hθ : supp θ = S.erase v) {B : Finset W} (hB : B.Nonempty) :
    supp (Function.update θ v B) = S := by
  ext u
  rcases eq_or_ne u v with rfl | hne
  · simp [hv, hB]
  · rw [mem_supp, Function.update_of_ne hne, ← mem_supp, hθ, mem_erase]
    simp [hne]

omit [Fintype W] [LinearOrder W] in
theorem sizeBefore_clear_self (η : V → Finset W) : sizeBefore (clear η v) v = sizeBefore η v :=
  sum_congr rfl fun u hu => by rw [clear_of_ne (mem_filter.1 hu).2.ne]

theorem neg_one_pow_smul_self (k : ℕ) (x : M) : (-1 : ℤ) ^ k • (-1 : ℤ) ^ k • x = x := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

omit [LinearOrder W] [Fintype W] in
/-- The value of an inserted function at a cell. -/
theorem insertAt_cut {P : Finset W → Prop} {e : ℕ} (h : η ∈ L) (hS : supp η = S) (hP : P (η v))
    (hK : clear η v ∈ K) {B : Finset W} (hB : η v = B) (f : (V → Finset W) → M) :
    insertAt L S v P e (cut K (S.erase v) fun θ =>
      (-1 : ℤ) ^ (e * sizeBefore θ v) • f (Function.update θ v B)) η = f η := by
  subst hB
  rw [insertAt_apply _ h hS hP, cut_of_mem hK (by rw [supp_clear, hS]), sizeBefore_clear_self,
    neg_one_pow_smul_self, clear, Function.update_idem, Function.update_eq_self]

omit [LinearOrder W] [Fintype W] in
/-- The value of an inserted function at the extension of a cell. -/
theorem insertAt_update {P : Finset W → Prop} {e : ℕ} {θ : V → Finset W} {B : Finset W}
    (z : (V → Finset W) → M) (hv : v ∈ S) (hθ : supp θ = S.erase v) (hB : B.Nonempty)
    (hL : Function.update θ v B ∈ L) (hP : P B) :
    insertAt L S v P e z (Function.update θ v B) = (-1 : ℤ) ^ (e * sizeBefore θ v) • z θ := by
  have hθv : θ v = ∅ := by
    rw [← not_nonempty_iff_eq_empty, ← mem_supp, hθ]
    exact notMem_erase _ _
  have hc : clear (Function.update θ v B) v = θ := by
    rw [clear_update, clear, ← hθv, Function.update_eq_self]
  rw [insertAt_apply _ hL (supp_update_nonempty hv hθ hB) (by rwa [Function.update_self]), hc,
    ← sizeBefore_clear_self, hc]

/-- The functions with support `S` in `L` are the functions with support `S ∖ {v}` in `K` together
with an arbitrary proper nonempty subset in the factor `v`. -/
def SphereAt (L K : JoinComplex V W) (S : Finset V) (v : V) : Prop :=
  ∀ η : V → Finset W, supp η = S → (η ∈ L ↔ clear η v ∈ K ∧ η v ≠ univ)

omit [LinearOrder W] in
theorem SphereAt.clear_mem (h : SphereAt L K S v) (hη : η ∈ L) (hS : supp η = S) :
    clear η v ∈ K := ((h η hS).1 hη).1

omit [LinearOrder W] in
theorem SphereAt.update_mem (h : SphereAt L K S v) (hv : v ∈ S) {θ : V → Finset W} (hθ : θ ∈ K)
    (hS : supp θ = S.erase v) {B : Finset W} (hB : B.Nonempty) (hB' : B ≠ univ) :
    Function.update θ v B ∈ L := by
  refine (h _ (supp_update_nonempty hv hS hB)).2 ⟨?_, by rwa [Function.update_self]⟩
  rw [clear_update]
  exact K.lower (clear_le θ v) hθ

theorem card_univ_erase (ω : W) : #((univ : Finset W).erase ω) = Fintype.card W - 1 := by
  rw [card_erase_of_mem (mem_univ ω), card_univ]

theorem insert_eq_univ_iff {B : Finset W} (h : ω ∉ B) : insert ω B = univ ↔ B = univ.erase ω :=
  ⟨fun h' => by rw [← h', erase_insert h], fun h' => by rw [h', insert_erase (mem_univ ω)]⟩

/-- The insertion of a factor `W ∖ {ω}` commutes with the coboundary up to a sign. -/
theorem suppCob_insertAt_top (hv : v ∈ S) (h : SphereAt L K S v) (hW : 3 ≤ Fintype.card W)
    {z : (V → Finset W) → M} (hz : Supported K (S.erase v) z) :
    suppCob L S (insertAt L S v (· = univ.erase ω) (Fintype.card W - 1) z) =
      (-1 : ℤ) ^ (Fintype.card W - 1) •
        insertAt L S v (· = univ.erase ω) (Fintype.card W - 1) (suppCob K (S.erase v) z) := by
  refine suppCob_insertAt (P := (· = univ.erase ω)) (fun h => ?_)
    (fun B hB => by rw [hB, card_univ_erase]) hv (fun η => h.clear_mem) (fun η hη hS => ?_) hz
  · have := congrArg card h
    rw [card_empty, card_univ_erase] at this
    omega
  · refine sum_eq_zero fun w hw => ?_
    rw [ite_eq_right, mul_zero]
    intro h'
    refine ((h η hS).1 hη).2 (eq_univ_of_card _ ?_)
    have := congrArg card h'
    rw [card_erase_of_mem hw, card_univ_erase] at this
    have := card_pos.2 ⟨w, hw⟩
    omega

/-- The matching for an isolated factor: the coboundary at the partner. -/
theorem suppCob_insert_isolated (hv : v ∈ S) (h : SphereAt L K S v)
    (hη : η ∈ L ∧ supp η = S ∧ ω ∉ η v ∧ η v ≠ univ.erase ω) (hc : ∀ j,
      (¬ (j ∈ L ∧ supp j = S ∧ ω ∉ j v ∧ j v ≠ univ.erase ω) ∨ 0 < 0) → f j = 0) :
    suppCob L S f (Function.update η v (insert ω (η v))) =
      joinSign (Function.update η v (insert ω (η v))) v ω • f η := by
  set ζ := Function.update η v (insert ω (η v)) with hζ
  have hζv : ζ v = insert ω (η v) := Function.update_self ..
  have hζS : supp ζ = S := (supp_update_insert (hη.2.1 ▸ hv)).trans hη.2.1
  have hζL : ζ ∈ L := by
    refine (h ζ hζS).2 ⟨?_, ?_⟩
    · rw [clear_update]
      exact h.clear_mem hη.1 hη.2.1
    · rw [hζv, Ne, insert_eq_univ_iff hη.2.2.1]
      exact hη.2.2.2
  rw [suppCob_apply hζL hζS, sum_eq_single v, sum_eq_single ω, eraseAt_update_insert hη.2.2.1]
  · intro w _ hw
    rw [hc _ (Or.inl fun h => h.2.2.1 ?_), smul_zero]
    rw [eraseAt_self, hζv]
    exact mem_erase.2 ⟨hw.symm, mem_insert_self _ _⟩
  · exact fun h => (h (hζv ▸ mem_insert_self _ _)).elim
  · intro u _ hu
    refine sum_eq_zero fun w _ => ?_
    rw [hc _ (Or.inl fun h => h.2.2.1 ?_), smul_zero]
    rw [eraseAt_of_ne hu.symm, hζv]
    exact mem_insert_self _ _
  · exact fun h => (h (mem_univ v)).elim

/-- The function on the cells with support `S ∖ {v}` given by the values for a fixed subset in the
factor `v`. -/
def valueAtFactor (K : JoinComplex V W) (S : Finset V) (v : V) (e : ℕ) (B : Finset W)
    (f : (V → Finset W) → M) : (V → Finset W) → M :=
  cut K (S.erase v) fun θ => (-1 : ℤ) ^ (e * sizeBefore θ v) • f (Function.update θ v B)

omit [LinearOrder W] [Fintype W] in
theorem supported_valueAtFactor (e : ℕ) (B : Finset W) (f : (V → Finset W) → M) :
    Supported K (S.erase v) (valueAtFactor K S v e B f) := supported_cut _

theorem singleton_ne_erase (hW : 3 ≤ Fintype.card W) {B : Finset W} (hB : #B = 1) :
    B ≠ univ.erase ω := fun h => by
  rw [h, card_univ_erase] at hB
  omega

omit [Fintype W] in
theorem card_ne_one_of_partner {a : Finset W} (ha : a.Nonempty) (h : ω ∉ a) :
    ¬ #(insert ω a) = 1 := by
  rw [card_insert_of_notMem h]
  have := ha.card_pos
  omega

/-- A function that vanishes on the partners, with a coboundary that vanishes on the partners, is
the sum of two inserted functions. -/
theorem eq_insertAt_add_insertAt (hv : v ∈ S) (h : SphereAt L K S v) (hW : 3 ≤ Fintype.card W)
    (hf : Supported L S f)
    (hf₀ : ∀ a, (a ∈ L ∧ supp a = S ∧ ω ∉ a v ∧ a v ≠ univ.erase ω) →
      f (Function.update a v (insert ω (a v))) = 0)
    (hf₁ : ∀ a, (a ∈ L ∧ supp a = S ∧ ω ∉ a v ∧ a v ≠ univ.erase ω) →
      suppCob L S f (Function.update a v (insert ω (a v))) = 0) :
    f = insertAt L S v (#· = 1) 1 (valueAtFactor K S v 1 {ω} f) +
      insertAt L S v (· = univ.erase ω) (Fintype.card W - 1)
        (valueAtFactor K S v (Fintype.card W - 1) (univ.erase ω) f) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_matching (suppCob L S)
    (fun η => η ∈ L ∧ supp η = S ∧ ω ∉ η v ∧ η v ≠ univ.erase ω)
    (fun η => Function.update η v (insert ω (η v)))
    (fun η => 0) (fun η => joinSign _ v ω)
    (fun _ => joinSign_mul_self _ _ _) (fun a ha c hc => suppCob_insert_isolated hv h ha hc)
    (fun η hη => ?_) fun a ha => ?_
  · by_cases hS : η ∈ L ∧ supp η = S
    swap
    · rw [Pi.sub_apply, Pi.add_apply, hf η hS, supported_insertAt _ _ _ η hS,
        supported_insertAt _ _ _ η hS, add_zero, sub_zero]
    rw [Pi.sub_apply, Pi.add_apply]
    by_cases hω : ω ∈ η v
    · have hne : ¬ η v = univ.erase ω := fun h' => by
        rw [h'] at hω
        exact notMem_erase _ _ hω
      rw [insertAt_of_not (P := (· = univ.erase ω)) _ hne, add_zero]
      by_cases h1 : #(η v) = 1
      · obtain ⟨w, hw⟩ := card_eq_one.1 h1
        obtain rfl : ω = w := mem_singleton.1 (hw ▸ hω)
        rw [valueAtFactor, insertAt_cut (P := (#· = 1)) hS.1 hS.2 h1
          (h.clear_mem hS.1 hS.2) hw, sub_self]
      · rw [insertAt_of_not (P := (#· = 1)) _ h1, sub_zero]
        have hav : eraseAt η v ω v = (η v).erase ω := eraseAt_self η v ω
        have ha : Function.update (eraseAt η v ω) v (insert ω (eraseAt η v ω v)) = η := by
          rw [hav, insert_erase hω]
          exact (Function.update_idem ..).trans (Function.update_eq_self v η)
        refine (congrArg f ha).symm.trans (hf₀ _ ⟨L.lower (eraseAt_le _ _ _) hS.1, ?_, ?_, ?_⟩)
        · rw [← hS.2]
          refine subset_antisymm (supp_eraseAt_subset _ _ _) fun u hu => ?_
          rcases eq_or_ne u v with rfl | hne'
          · rw [mem_supp, hav, ← card_pos, card_erase_of_mem hω]
            have := card_pos.2 ⟨ω, hω⟩
            omega
          · rwa [mem_supp, eraseAt_of_ne hne', ← mem_supp]
        · rw [hav]
          exact notMem_erase _ _
        · rw [hav, Ne, ← insert_eq_univ_iff (notMem_erase _ _), insert_erase hω]
          exact ((h η hS.2).1 hS.1).2
    · have htop : η v = univ.erase ω := by
        by_contra h'
        exact hη ⟨hS.1, hS.2, hω, h'⟩
      have h1 : ¬ #(η v) = 1 := fun h1 => singleton_ne_erase hW h1 htop
      rw [insertAt_of_not (P := (#· = 1)) _ h1, zero_add, valueAtFactor,
        insertAt_cut (P := (· = univ.erase ω)) hS.1 hS.2 htop (h.clear_mem hS.1 hS.2) htop,
        sub_self]
  · have h1 : ¬ #(Function.update a v (insert ω (a v)) v) = 1 := by
      rw [Function.update_self]
      exact card_ne_one_of_partner (mem_supp.1 (ha.2.1.symm ▸ hv : v ∈ supp a)) ha.2.2.1
    have h2 : ¬ Function.update a v (insert ω (a v)) v = univ.erase ω := fun h' => by
      rw [Function.update_self] at h'
      exact notMem_erase ω univ (h' ▸ mem_insert_self _ _)
    rw [map_sub, map_add, Pi.sub_apply, hf₁ a ha, Pi.add_apply,
      suppCob_insertAt_one hv (fun η => h.clear_mem) (supported_valueAtFactor _ _ _),
      suppCob_insertAt_top hv h hW (supported_valueAtFactor _ _ _), Pi.neg_apply, Pi.smul_apply,
      insertAt_of_not (P := (#· = 1)) _ h1, insertAt_of_not (P := (· = univ.erase ω)) _ h2,
      smul_zero, neg_zero, add_zero, sub_zero]

theorem insertAt_add_insertAt_injective (hv : v ∈ S) (h : SphereAt L K S v)
    (hW : 3 ≤ Fintype.card W) {z₀ z₁ : (V → Finset W) → M} (hz₀ : Supported K (S.erase v) z₀)
    (hz₁ : Supported K (S.erase v) z₁)
    (h₀ : insertAt L S v (#· = 1) 1 z₀ +
      insertAt L S v (· = univ.erase ω) (Fintype.card W - 1) z₁ = 0) : z₀ = 0 ∧ z₁ = 0 := by
  have hne : (univ.erase ω : Finset W).Nonempty := by
    rw [← card_pos, card_univ_erase]
    omega
  have hu : ({ω} : Finset W) ≠ univ := fun h' => by
    have := congrArg card h'
    rw [card_singleton, card_univ] at this
    omega
  have hu' : (univ.erase ω : Finset W) ≠ univ := fun h' =>
    notMem_erase ω univ (by rw [h']; exact mem_univ ω)
  constructor
  · funext θ
    by_cases hθ : θ ∈ K ∧ supp θ = S.erase v
    swap
    · exact hz₀ θ hθ
    have := congrFun h₀ (Function.update θ v {ω})
    rw [Pi.add_apply, insertAt_update _ hv hθ.2 (singleton_nonempty ω)
      (h.update_mem hv hθ.1 hθ.2 (singleton_nonempty ω) hu) (card_singleton ω),
      insertAt_of_not (P := (· = univ.erase ω)) _ (by
        rw [Function.update_self]
        exact singleton_ne_erase hW (card_singleton ω)), add_zero, Pi.zero_apply] at this
    rw [← neg_one_pow_smul_self (1 * sizeBefore θ v) (z₀ θ), this, smul_zero]
    rfl
  · funext θ
    by_cases hθ : θ ∈ K ∧ supp θ = S.erase v
    swap
    · exact hz₁ θ hθ
    have := congrFun h₀ (Function.update θ v (univ.erase ω))
    rw [Pi.add_apply, insertAt_update (P := (· = univ.erase ω)) _ hv hθ.2 hne
      (h.update_mem hv hθ.1 hθ.2 hne hu') rfl,
      insertAt_of_not (P := (#· = 1)) _ (by
        rw [Function.update_self]
        exact fun h' => singleton_ne_erase hW h' rfl), zero_add, Pi.zero_apply] at this
    rw [← neg_one_pow_smul_self ((Fintype.card W - 1) * sizeBefore θ v) (z₁ θ), this, smul_zero]
    rfl

variable (ω) in
/-- **Elimination of an isolated factor**, first part: every cocycle is cohomologous to the sum of
two inserted functions, one with one element in the factor `v` and one with `W ∖ {ω}`. -/
theorem exists_eq_insertAt_add_insertAt (hv : v ∈ S) (h : SphereAt L K S v)
    (hW : 3 ≤ Fintype.card W) (hf : Supported L S f) (hd : suppCob L S f = 0) :
    ∃ z₀ z₁ g : (V → Finset W) → M, Supported K (S.erase v) z₀ ∧ Supported K (S.erase v) z₁ ∧
      Supported L S g ∧ f = insertAt L S v (#· = 1) 1 z₀ +
        insertAt L S v (· = univ.erase ω) (Fintype.card W - 1) z₁ + suppCob L S g := by
  obtain ⟨g, hg, h'⟩ := exists_sub_eq_zero_of_matching (suppCob L S)
    (fun η => η ∈ L ∧ supp η = S ∧ ω ∉ η v ∧ η v ≠ univ.erase ω)
    (fun η => Function.update η v (insert ω (η v)))
    (fun η => 0) (fun η => joinSign _ v ω)
    (fun _ => joinSign_mul_self _ _ _) (fun a ha c hc => suppCob_insert_isolated hv h ha hc) f
  have hgS : Supported L S g := fun η hη => hg η fun h => hη ⟨h.1, h.2.1⟩
  refine ⟨_, _, g, supported_valueAtFactor _ _ _, supported_valueAtFactor _ _ _, hgS,
    sub_eq_iff_eq_add.1 (eq_insertAt_add_insertAt hv h hW (hf.sub (supported_suppCob g)) h'
      fun a _ => ?_)⟩
  rw [map_sub, hd, suppCob_suppCob hgS, sub_zero, Pi.zero_apply]

/-- **Elimination of an isolated factor**, second part: if the sum of two inserted functions is a
coboundary, then both functions are coboundaries. -/
theorem exists_eq_suppCob_of_insertAt_add (hv : v ∈ S) (h : SphereAt L K S v)
    (hW : 3 ≤ Fintype.card W) {z₀ z₁ : (V → Finset W) → M} (hz₀ : Supported K (S.erase v) z₀)
    (hz₁ : Supported K (S.erase v) z₁) (hg : Supported L S g)
    (hd : insertAt L S v (#· = 1) 1 z₀ +
      insertAt L S v (· = univ.erase ω) (Fintype.card W - 1) z₁ = suppCob L S g) :
    ∃ z₀' z₁', Supported K (S.erase v) z₀' ∧ Supported K (S.erase v) z₁' ∧
      z₀ = suppCob K (S.erase v) z₀' ∧ z₁ = suppCob K (S.erase v) z₁' := by
  obtain ⟨g', hg', h'⟩ := exists_sub_eq_zero_of_matching (suppCob L S)
    (fun η => η ∈ L ∧ supp η = S ∧ ω ∉ η v ∧ η v ≠ univ.erase ω)
    (fun η => Function.update η v (insert ω (η v)))
    (fun η => 0) (fun η => joinSign _ v ω)
    (fun _ => joinSign_mul_self _ _ _) (fun a ha c hc => suppCob_insert_isolated hv h ha hc) g
  have hgS : Supported L S g' := fun η hη => hg' η fun h => hη ⟨h.1, h.2.1⟩
  have h₁ : suppCob L S (g - suppCob L S g') = insertAt L S v (#· = 1) 1 z₀ +
      insertAt L S v (· = univ.erase ω) (Fintype.card W - 1) z₁ := by
    rw [map_sub, suppCob_suppCob hgS, sub_zero, hd]
  have h₂ := eq_insertAt_add_insertAt hv h hW (hg.sub (supported_suppCob g')) h' fun a ha => by
    rw [h₁, Pi.add_apply, insertAt_of_not (P := (#· = 1)), insertAt_of_not (P := (· = _)), add_zero]
    · rw [Function.update_self]
      exact fun h' => notMem_erase ω univ (h' ▸ mem_insert_self _ _)
    · rw [Function.update_self]
      exact card_ne_one_of_partner (mem_supp.1 (ha.2.1.symm ▸ hv : v ∈ supp a)) ha.2.2.1
  set y₀ := valueAtFactor K S v 1 {ω} (g - suppCob L S g')
  set y₁ := valueAtFactor K S v (Fintype.card W - 1) (univ.erase ω) (g - suppCob L S g')
  have hy₀ : Supported K (S.erase v) y₀ := supported_cut _
  have hy₁ : Supported K (S.erase v) y₁ := supported_cut _
  rw [h₂, map_add, suppCob_insertAt_one hv (fun η => h.clear_mem) hy₀,
    suppCob_insertAt_top hv h hW hy₁, ← map_neg, ← map_zsmul, ← sub_eq_zero, add_sub_add_comm,
    ← map_sub, ← map_sub] at h₁
  obtain ⟨h₃, h₄⟩ := insertAt_add_insertAt_injective hv h hW
    ((supported_suppCob _).neg.sub hz₀) (((supported_suppCob _).zsmul _).sub hz₁) h₁
  refine ⟨-y₀, (-1 : ℤ) ^ (Fintype.card W - 1) • y₁, hy₀.neg, hy₁.zsmul _, ?_, ?_⟩
  · rw [map_neg, ← sub_eq_zero.1 h₃]
  · rw [map_zsmul, ← sub_eq_zero.1 h₄]

end Sphere

end TopComb.JoinComplex
