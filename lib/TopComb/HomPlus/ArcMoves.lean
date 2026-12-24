module

public import TopComb.HomPlus.PathCohomology

/-!
# The change of the vertex representatives of arcs

Let `L` be a complex of joins of simplices with the vertices `Fin n` in every factor, and let `S` be
a set of factors. If the factors `a < b` in `S` are adjacent, that is, if `η a` and `η b` are
disjoint for all cells `η` of `L` with support `S`, then the cocycles `σ_{Q ∪ a}^S` and `σ_{Q ∪
b}^S` are cohomologous up to a sign. This file proves this with the exact sign, for coefficients in
an arbitrary abelian group and `n ≥ 3`.

* `JoinComplex.Cohomologous L S f g`: the functions `f` and `g` differ by the coboundary of a
  function on the cells of `L` with support `S`.
* `JoinComplex.sum_patternCochain_of_notMem`, `JoinComplex.sum_patternCochain_of_mem`: the terms of
  the coboundary of a pattern.
* `JoinComplex.splitCochain`: the cochain for a decomposition `(α, αᶜ)` of the set of colours on the
  factors `a` and `b`. `JoinComplex.splitCochain_step` moves one colour from `b` to `a`.
* `JoinComplex.cohomologous_arcCochain`: `σ_{Q ∪ a}^S ~ (-1)^{n k + 1} σ_{Q ∪ b}^S`, where `k` is
  the number of vertices, with multiplicities, of the cells in the factors between `a` and `b`. In
  particular the sign is `-1` if no factor of `S` lies between `a` and `b`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.3.2, p. 357, and
  Subsection 20.6.2, pp. 370–371.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

universe u

/-! ### Cohomologous functions -/

section Cohomologous

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {M : Type*} [AddCommGroup M]
  {L : JoinComplex V W} {S : Finset V} {f g h : (V → Finset W) → M}

variable (L S) in
/-- Two functions on the cells with support `S` are cohomologous if they differ by a coboundary. -/
def Cohomologous (f g : (V → Finset W) → M) : Prop :=
  ∃ h, Supported L S h ∧ f = g + suppCob L S h

theorem Cohomologous.refl (f : (V → Finset W) → M) : Cohomologous L S f f :=
  ⟨0, supported_zero, by rw [map_zero, add_zero]⟩

theorem Cohomologous.symm (h : Cohomologous L S f g) : Cohomologous L S g f := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨-k, hk.neg, by rw [h, map_neg, add_neg_cancel_right]⟩

theorem Cohomologous.trans (h₁ : Cohomologous L S f g) (h₂ : Cohomologous L S g h) :
    Cohomologous L S f h := by
  obtain ⟨k, hk, h₁⟩ := h₁
  obtain ⟨l, hl, h₂⟩ := h₂
  exact ⟨l + k, hl.add hk, by rw [h₁, h₂, map_add, add_assoc]⟩

theorem Cohomologous.zsmul (a : ℤ) (h : Cohomologous L S f g) :
    Cohomologous L S (a • f) (a • g) := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨a • k, hk.zsmul a, by rw [h, map_zsmul, smul_add]⟩

theorem Cohomologous.add {f' g' : (V → Finset W) → M} (h₁ : Cohomologous L S f g)
    (h₂ : Cohomologous L S f' g') : Cohomologous L S (f + f') (g + g') := by
  obtain ⟨k, hk, h₁⟩ := h₁
  obtain ⟨l, hl, h₂⟩ := h₂
  exact ⟨k + l, hk.add hl, by rw [h₁, h₂, map_add, add_add_add_comm]⟩

theorem Cohomologous.sum {ι : Type*} {s : Finset ι} {F G : ι → (V → Finset W) → M}
    (h : ∀ i ∈ s, Cohomologous L S (F i) (G i)) :
    Cohomologous L S (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .refl _
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- A relation `(-1)^a f ± (-1)^b g = δ h` with signs. -/
theorem cohomologous_of_suppCob_eq {a b : ℕ} (hh : Supported L S h)
    (H : suppCob L S h = (-1 : ℤ) ^ a • f + (-1 : ℤ) ^ b • g) :
    Cohomologous L S f ((-1 : ℤ) ^ (1 + a + b) • g) := by
  refine ⟨(-1 : ℤ) ^ a • h, hh.zsmul _, ?_⟩
  rw [map_zsmul, H, smul_add, neg_one_pow_smul_self, smul_smul, pow_add, pow_add, pow_one,
    mul_assoc, neg_one_mul, neg_smul]
  abel

end Cohomologous

/-! ### The coboundary of a pattern -/

section PatternCob

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {M : Type*} [AddCommGroup M]
  {L : JoinComplex V W} {S Q : Finset V} {φ : V → Finset W} {η : V → Finset W} {u v : V}

/-- The terms of the coboundary of a pattern for a factor without a prescribed value cancel. -/
theorem sum_patternCochain_of_notMem (x : M) (hη : η ∈ L) (hS : supp η = S) (hu : u ∉ Q) :
    ∑ w ∈ η u, joinSign η u w • patternCochain L S Q φ x (eraseAt η u w) = 0 := by
  by_cases hP : (∀ v ∈ Q, η v = φ v) ∧ (∀ v ∈ S, v ∉ Q → v ≠ u → #(η v) = 1) ∧ #(η u) = 2
  · have huS : u ∈ S := by
      rw [← hS, mem_supp, ← card_pos, hP.2.2]
      exact two_pos
    have hval : ∀ w ∈ η u, patternCochain L S Q φ x (eraseAt η u w) = x := by
      intro w hw
      have hc : #(eraseAt η u w u) = 1 := by
        rw [eraseAt_self, card_erase_of_mem hw, hP.2.2]
      refine patternCochain_of_pattern x (L.lower (eraseAt_le _ _ _) hη) ?_
        ⟨fun v hv => ?_, fun v hv hvQ => ?_⟩
      · rw [← hS]
        refine subset_antisymm (supp_eraseAt_subset _ _ _) fun v hv => ?_
        rcases eq_or_ne v u with rfl | hne
        · rw [mem_supp, ← card_pos, hc]
          exact one_pos
        · rwa [mem_supp, eraseAt_of_ne hne, ← mem_supp]
      · rw [eraseAt_of_ne (ne_of_mem_of_not_mem hv hu), hP.1 v hv]
      · rcases eq_or_ne v u with rfl | hne
        · exact hc
        · rw [eraseAt_of_ne hne, hP.2.1 v hv hvQ hne]
    rw [sum_congr rfl fun w hw => by rw [hval w hw], ← sum_smul]
    have h := sum_sign_card_one (η u)
    have : ∑ w ∈ η u, joinSign η u w = 0 := by
      simp only [joinSign_eq, ← sum_mul]
      rw [mul_eq_zero]
      left
      rw [← h]
      refine sum_congr rfl fun w hw => ?_
      rw [ite_eq_left (by rw [card_erase_of_mem hw, hP.2.2]), mul_one]
    rw [this, zero_smul]
  · refine sum_eq_zero fun w hw => ?_
    rw [patternCochain_of_not, smul_zero]
    intro h
    refine hP ⟨fun v hv => ?_, fun v hv hvQ hne => ?_, ?_⟩
    · rw [← h.1 v hv, eraseAt_of_ne (ne_of_mem_of_not_mem hv hu)]
    · rw [← h.2 v hv hvQ, eraseAt_of_ne hne]
    · have := h.2 u (hS ▸ mem_supp.2 ⟨w, hw⟩) hu
      rw [eraseAt_self, card_erase_of_mem hw] at this
      omega

/-- The terms of the coboundary of a pattern for a factor `u` with the prescribed value `φ u`, if
only the element `c` can be added to `φ u`. -/
theorem sum_patternCochain_of_mem (x : M) {c : W} (hu : u ∈ Q) (hc : c ∉ φ u)
    (hne : (φ u).Nonempty) (hη : η ∈ L) (hS : supp η = S)
    (h : ∀ w, w ∉ φ u → (∀ v ∈ Q, v ≠ u → η v = φ v) → η u = insert w (φ u) → w = c) :
    ∑ w ∈ η u, joinSign η u w • patternCochain L S Q φ x (eraseAt η u w) =
      (-1 : ℤ) ^ (#{y ∈ φ u | y < c} + patternBefore S Q φ u) •
        patternCochain L S Q (Function.update φ u (insert c (φ u))) x η := by
  have key : ∀ w ∈ η u, IsPattern S Q φ (eraseAt η u w) →
      w = c ∧ IsPattern S Q (Function.update φ u (insert c (φ u))) η := by
    intro w hw hP
    have hw' : (η u).erase w = φ u := by rw [← eraseAt_self, hP.1 u hu]
    have hins : η u = insert w (φ u) := by rw [← hw', insert_erase hw]
    have hwc : w = c := h w (by rw [← hw']; exact notMem_erase _ _)
      (fun v hv hvu => by rw [← hP.1 v hv, eraseAt_of_ne hvu]) hins
    refine ⟨hwc, fun v hv => ?_, fun v hv hvQ => ?_⟩
    · rcases eq_or_ne v u with rfl | hvu
      · rw [Function.update_self, hins, hwc]
      · rw [Function.update_of_ne hvu, ← hP.1 v hv, eraseAt_of_ne hvu]
    · rw [← hP.2 v hv hvQ, eraseAt_of_ne (ne_of_mem_of_not_mem hu hvQ).symm]
  by_cases hP : IsPattern S Q (Function.update φ u (insert c (φ u))) η
  · have hu' : η u = insert c (φ u) := by rw [hP.1 u hu, Function.update_self]
    have hcu : c ∈ η u := hu' ▸ mem_insert_self _ _
    have hP' : IsPattern S Q φ (eraseAt η u c) := by
      refine ⟨fun v hv => ?_, fun v hv hvQ => ?_⟩
      · rcases eq_or_ne v u with rfl | hvu
        · rw [eraseAt_self, hu', erase_insert hc]
        · rw [eraseAt_of_ne hvu, hP.1 v hv, Function.update_of_ne hvu]
      · rw [eraseAt_of_ne (ne_of_mem_of_not_mem hu hvQ).symm, hP.2 v hv hvQ]
    have hs : supp (eraseAt η u c) = S := by
      rw [← hS]
      refine subset_antisymm (supp_eraseAt_subset _ _ _) fun v hv => ?_
      rcases eq_or_ne v u with rfl | hvu
      · rw [mem_supp, hP'.1 v hu]
        exact hne
      · rwa [mem_supp, eraseAt_of_ne hvu, ← mem_supp]
    rw [sum_eq_single_of_mem c hcu, patternCochain_of_pattern x hη hS hP,
      patternCochain_of_pattern x (L.lower (eraseAt_le _ _ _) hη) hs hP', joinSign, joinExponent]
    · congr 3
      · congr 1
        rw [hu', filter_insert, ite_eq_right (lt_irrefl c)]
      · rw [← sizeBefore_of_isPattern hP' hs.le, sizeBefore_eraseAt_self]
        rfl
    · intro w hw hwc
      rw [patternCochain_of_not x fun h => hwc (key w hw h).1, smul_zero]
  · rw [patternCochain_of_not x hP, smul_zero]
    refine sum_eq_zero fun w hw => ?_
    rw [patternCochain_of_not x fun h => hP (key w hw h).2, smul_zero]

end PatternCob

/-! ### Moving a representative along an edge -/

section Move

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ} {M : Type*} [AddCommGroup M]
  {L : JoinComplex V (Fin n)} {S Q : Finset V} {a b : V} {ω : Fin n}

variable (L S Q a b ω) in
/-- The cochain for a decomposition of the set of colours into `α` and its complement, on the
vertices `a` and `b`, and the values of the cochain `σ_Q^S` on the other vertices. -/
def splitCochain (α β : Finset (Fin n)) : M →+ ((V → Finset (Fin n)) → M) :=
  patternCochain L S (insert a (insert b Q))
    (Function.update (Function.update (fun _ => univ.erase ω) b β) a α)

/-- The number of vertices of the cells of `σ_Q^S` in the factors between `a` and `b`. -/
def sizeBetween (n : ℕ) (S Q : Finset V) (a b : V) : ℕ :=
  ∑ u with a < u ∧ u < b, if u ∈ Q then n - 1 else if u ∈ S then 1 else 0

/-- Moving the element `c` from the factor `b` to the factor `a`. -/
theorem splitCochain_step (hab : a < b) (haQ : a ∉ Q) (hbQ : b ∉ Q)
    (hd : ∀ η ∈ L, supp η = S → Disjoint (η a) (η b))
    (hQ : ∀ η ∈ L, supp η = S → ∀ u ∈ Q, η u ≠ univ) {α : Finset (Fin n)} {c : Fin n}
    (hc : c ∉ α) (hα : α.Nonempty) (hα' : insert c α ≠ univ) (x : M) :
    Cohomologous L S (splitCochain L S Q a b ω (insert c α) (insert c α)ᶜ x)
      ((-1 : ℤ) ^ (1 + (c.val + #α + sizeBetween n S Q a b)) •
        splitCochain L S Q a b ω α αᶜ x) := by
  set β := (insert c α)ᶜ with hβ
  have hcβ : c ∉ β := by simp [hβ]
  have hαβ : αᶜ = insert c β := by
    ext y
    by_cases hy : y = c
    · subst hy
      simp [hc]
    · simp [hβ, hy]
  have hβne : β.Nonempty := by
    rw [nonempty_iff_ne_empty, hβ, Ne, compl_eq_empty_iff]
    exact hα'
  have hmem : ∀ y, y ≠ c → y ∉ α → y ∈ β := fun y hy hyα => by simp [hβ, hy, hyα]
  set φ := Function.update (Function.update (fun _ : V => univ.erase ω) b β) a α with hφ
  have hφa : φ a = α := Function.update_self ..
  have hφb : φ b = β := by rw [hφ, Function.update_of_ne hab.ne', Function.update_self]
  have hφQ : ∀ u ∈ Q, φ u = univ.erase ω := fun u hu => by
    rw [hφ, Function.update_of_ne (ne_of_mem_of_not_mem hu haQ),
      Function.update_of_ne (ne_of_mem_of_not_mem hu hbQ)]
  set T := insert a (insert b Q) with hT
  have haT : a ∈ T := mem_insert_self _ _
  have hbT : b ∈ T := mem_insert_of_mem (mem_insert_self _ _)
  have hφ₁ : Function.update φ a (insert c (φ a)) =
      Function.update (Function.update (fun _ => univ.erase ω) b β) a (insert c α) := by
    rw [hφa, hφ, Function.update_idem]
  have hφ₂ : Function.update φ b (insert c (φ b)) =
      Function.update (Function.update (fun _ => univ.erase ω) b (insert c β)) a α := by
    rw [hφb, hφ, Function.update_comm hab.ne', Function.update_idem]
    exact Function.update_comm hab.ne _ _ _
  have hcount : #{y ∈ α | y < c} + #{y ∈ β | y < c} = c.val := by
    rw [← card_union_of_disjoint, ← filter_union]
    · have : {y ∈ α ∪ β | y < c} = Iio c := by
        ext y
        rw [mem_filter, mem_union, mem_Iio, and_iff_right_iff_imp]
        intro hy
        by_cases hyα : y ∈ α
        · exact Or.inl hyα
        · exact Or.inr (hmem y hy.ne hyα)
      rw [this, Fin.card_Iio]
    · refine disjoint_filter_filter (disjoint_left.2 fun y hy hy' => ?_)
      rw [hβ, mem_compl, mem_insert, not_or] at hy'
      exact hy'.2 hy
  have hbefore : patternBefore S T φ b =
      patternBefore S T φ a + #α + sizeBetween n S Q a b := by
    have hsplit : ({u | u < b} : Finset V) =
        insert a ({u | u < a} : Finset V) ∪ ({u | a < u ∧ u < b} : Finset V) := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_insert]
      constructor
      · intro hu
        rcases lt_trichotomy u a with h | h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨h, hu⟩
      · rintro ((rfl | h) | h)
        · exact hab
        · exact h.trans hab
        · exact h.2
    rw [patternBefore, hsplit, sum_union, sum_insert (by simp), ite_eq_left haT, hφa,
      patternBefore, sizeBetween, add_comm #α]
    · congr 1
      refine sum_congr rfl fun u hu => ?_
      have hu' := (mem_filter.1 hu).2
      have h : u ∈ T ↔ u ∈ Q := by
        rw [hT, mem_insert, mem_insert]
        simp [hu'.1.ne', hu'.2.ne]
      by_cases huQ : u ∈ Q
      · rw [ite_eq_left (h.2 huQ), ite_eq_left huQ, hφQ u huQ, card_univ_erase, Fintype.card_fin]
      · rw [ite_eq_right (h.not.2 huQ), ite_eq_right huQ]
    · rw [disjoint_left]
      intro u hu hu'
      have hu' := (mem_filter.1 hu').2.1
      rcases mem_insert.1 hu with rfl | hu
      · exact lt_irrefl _ hu'
      · exact lt_asymm hu' (mem_filter.1 hu).2
  have hcob : suppCob L S (patternCochain L S T φ x) =
      (-1 : ℤ) ^ (#{y ∈ φ a | y < c} + patternBefore S T φ a) •
        splitCochain L S Q a b ω (insert c α) β x +
      (-1 : ℤ) ^ (#{y ∈ φ b | y < c} + patternBefore S T φ b) •
        splitCochain L S Q a b ω α αᶜ x := by
    funext η
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    by_cases hη : η ∈ L ∧ supp η = S
    swap
    · rw [suppCob_of_not hη, splitCochain, splitCochain, supported_patternCochain x η hη,
        supported_patternCochain x η hη, smul_zero, smul_zero, add_zero]
    have hdisj := hd η hη.1 hη.2
    rw [suppCob_apply hη.1 hη.2, ← sum_subset (subset_univ ({a, b} : Finset V)), sum_pair hab.ne,
      sum_patternCochain_of_mem x haT (hφa.symm ▸ hc) (hφa.symm ▸ hα) hη.1 hη.2,
      sum_patternCochain_of_mem x hbT (hφb.symm ▸ hcβ) (hφb.symm ▸ hβne) hη.1 hη.2, hφ₁, hφ₂,
      ← hαβ]
    · rfl
    · intro w hw h h'
      by_contra hwc
      have hwα : w ∈ α := by
        by_contra hwα
        exact hw (hφb.symm ▸ hmem w hwc hwα)
      rw [h a haT hab.ne, hφa, h'] at hdisj
      exact disjoint_left.1 hdisj hwα (mem_insert_self _ _)
    · intro w hw h h'
      by_contra hwc
      have hwβ : w ∈ β := hmem w hwc (hφa ▸ hw)
      rw [h b hbT hab.ne', hφb, h'] at hdisj
      exact disjoint_left.1 hdisj (mem_insert_self _ _) hwβ
    · intro u _ hu
      rw [mem_insert, mem_singleton, not_or] at hu
      by_cases huT : u ∈ T
      · have huQ : u ∈ Q := by
          rw [hT, mem_insert, mem_insert] at huT
          exact (huT.resolve_left hu.1).resolve_left hu.2
        refine sum_eq_zero fun w hw => ?_
        rw [patternCochain_of_not, smul_zero]
        intro h
        have h' := h.1 u huT
        rw [eraseAt_self, hφQ u huQ] at h'
        have hwω : w = ω := by
          by_contra hne
          have : w ∈ univ.erase ω := mem_erase.2 ⟨hne, mem_univ _⟩
          rw [← h'] at this
          exact notMem_erase _ _ this
        refine hQ η hη.1 hη.2 u huQ ?_
        rw [← insert_erase hw, h', hwω, insert_erase (mem_univ ω)]
      · exact sum_patternCochain_of_notMem x hη.1 hη.2 huT
  have := cohomologous_of_suppCob_eq (supported_patternCochain x) hcob
  rw [hφa, hφb, hbefore] at this
  convert this using 2
  refine neg_one_pow_congr ?_
  rw [← hcount]
  simp only [Nat.even_iff]
  omega

/-- **The change of the vertex representative** (first form). If `a < b` are adjacent, that is, if
the sets `η a` and `η b` are disjoint for all cells, then the cochain with the representative `a` is
cohomologous to `(-1)^{n k + 1}` times the cochain with the representative `b`, where `k` is the
number of vertices of the cells between `a` and `b`. The element `ω` is the last element. -/
theorem cohomologous_arcCochain (hn : 3 ≤ n) (hω : ω.val + 1 = n) (hab : a < b) (haS : a ∈ S)
    (hbS : b ∈ S) (haQ : a ∉ Q) (hbQ : b ∉ Q)
    (hd : ∀ η ∈ L, supp η = S → Disjoint (η a) (η b))
    (hQ : ∀ η ∈ L, supp η = S → ∀ u ∈ Q, η u ≠ univ) (x : M) :
    Cohomologous L S (arcCochain L S ω (insert a Q) x)
      ((-1 : ℤ) ^ (n * sizeBetween n S Q a b + 1) • arcCochain L S ω (insert b Q) x) := by
  set k := sizeBetween n S Q a b
  let Z : Finset (Fin n) → (V → Finset (Fin n)) → M := fun α => splitCochain L S Q a b ω α αᶜ x
  have step : ∀ (α : Finset (Fin n)) (c : Fin n), c ∉ α → α.Nonempty → insert c α ≠ univ →
      Cohomologous L S (Z (insert c α)) ((-1 : ℤ) ^ (1 + (c.val + #α + k)) • Z α) :=
    fun α c hc hα hα' => splitCochain_step hab haQ hbQ hd hQ hc hα hα' x
  have hωe : ∀ y : Fin n, y ≠ ω ↔ y.val < n - 1 := fun y => by
    rw [Ne, Fin.ext_iff]
    omega
  -- the cochain with the representative `a`
  have ha : arcCochain L S ω (insert a Q) x = Z (univ.erase ω) := by
    funext η
    by_cases hη : η ∈ L ∧ supp η = S
    swap
    · rw [supported_arcCochain _ x η hη]
      exact (supported_patternCochain x η hη).symm
    have h : IsPattern S (insert a Q) (fun _ => univ.erase ω) η ↔
        IsPattern S (insert a (insert b Q)) (Function.update (Function.update
          (fun _ => univ.erase ω) b (univ.erase ω)ᶜ) a (univ.erase ω)) η := by
      have hc : (univ.erase ω : Finset (Fin n))ᶜ = {ω} := by
        ext y
        simp
      rw [hc]
      constructor
      · refine fun h => ⟨fun u hu => ?_, fun u hu huT => ?_⟩
        · rcases eq_or_ne u a with rfl | hua
          · rw [Function.update_self, h.1 u (mem_insert_self _ _)]
          rw [Function.update_of_ne hua]
          rcases eq_or_ne u b with rfl | hub
          · rw [Function.update_self]
            obtain ⟨w, hw⟩ := card_eq_one.1 (h.2 u hbS (by simp [hua, hbQ]))
            have := hd η hη.1 hη.2
            rw [h.1 a (mem_insert_self _ _), hw, disjoint_singleton_right, mem_erase, not_and,
              imp_not_comm] at this
            rw [hw, not_not.1 (this (mem_univ w))]
          · rw [Function.update_of_ne hub, h.1 u]
            rw [mem_insert, mem_insert] at hu
            exact mem_insert_of_mem ((hu.resolve_left hua).resolve_left hub)
        · rw [mem_insert, mem_insert, not_or, not_or] at huT
          exact h.2 u hu (by simp [huT.1, huT.2.2])
      · refine fun h => ⟨fun u hu => ?_, fun u hu huT => ?_⟩
        · rcases eq_or_ne u a with rfl | hua
          · rw [h.1 u (mem_insert_self _ _), Function.update_self]
          have huQ := (mem_insert.1 hu).resolve_left hua
          rw [h.1 u (mem_insert_of_mem (mem_insert_of_mem huQ)), Function.update_of_ne hua,
            Function.update_of_ne (ne_of_mem_of_not_mem huQ hbQ)]
        · rw [mem_insert, not_or] at huT
          rcases eq_or_ne u b with rfl | hub
          · rw [h.1 u (by simp), Function.update_of_ne huT.1, Function.update_self,
              card_singleton]
          · exact h.2 u hu (by simp [huT.1, huT.2, hub])
    classical
    refine (patternCochain_apply x hη.1 hη.2).trans
      (Eq.trans ?_ (patternCochain_apply x hη.1 hη.2).symm)
    exact if_congr h rfl rfl
  -- the cochain with the representative `b`
  have hb : arcCochain L S ω (insert b Q) x = Z {ω} := by
    funext η
    by_cases hη : η ∈ L ∧ supp η = S
    swap
    · rw [supported_arcCochain _ x η hη]
      exact (supported_patternCochain x η hη).symm
    have h : IsPattern S (insert b Q) (fun _ => univ.erase ω) η ↔
        IsPattern S (insert a (insert b Q)) (Function.update (Function.update
          (fun _ => univ.erase ω) b {ω}ᶜ) a {ω}) η := by
      have hc : ({ω} : Finset (Fin n))ᶜ = univ.erase ω := by
        ext y
        simp
      rw [hc, Function.update_eq_self_iff.2 rfl]
      constructor
      · refine fun h => ⟨fun u hu => ?_, fun u hu huT => ?_⟩
        · rcases eq_or_ne u a with rfl | hua
          · rw [Function.update_self]
            obtain ⟨w, hw⟩ := card_eq_one.1 (h.2 u haS (by simp [hab.ne, haQ]))
            have := hd η hη.1 hη.2
            rw [h.1 b (mem_insert_self _ _), hw, disjoint_singleton_left, mem_erase, not_and,
              imp_not_comm] at this
            rw [hw, not_not.1 (this (mem_univ w))]
          · rw [Function.update_of_ne hua, h.1 u ((mem_insert.1 hu).resolve_left hua)]
        · exact h.2 u hu fun h' => huT (mem_insert_of_mem h')
      · refine fun h => ⟨fun u hu => ?_, fun u hu huT => ?_⟩
        · have hua : u ≠ a := by
            rintro rfl
            rcases mem_insert.1 hu with rfl | hu
            · exact lt_irrefl _ hab
            · exact haQ hu
          rw [h.1 u (mem_insert_of_mem hu), Function.update_of_ne hua]
        · rcases eq_or_ne u a with rfl | hua
          · rw [h.1 u (mem_insert_self _ _), Function.update_self, card_singleton]
          · exact h.2 u hu (by rw [mem_insert, not_or]; exact ⟨hua, huT⟩)
    classical
    refine (patternCochain_apply x hη.1 hη.2).trans
      (Eq.trans ?_ (patternCochain_apply x hη.1 hη.2).symm)
    exact if_congr h rfl rfl
  let z : Fin n := ⟨0, by omega⟩
  -- from `{0}` to the complement of `ω`
  have h₁ : ∀ j, j + 1 ≤ n - 1 → Cohomologous L S (Z {y | y.val < j + 1})
      ((-1 : ℤ) ^ (j * (1 + k)) • Z {z}) := by
    intro j
    induction j with
    | zero =>
      intro _
      have : ({y | y.val < 0 + 1} : Finset (Fin n)) = {z} := by
        ext y
        simp [z, Fin.ext_iff]
      rw [this, zero_mul, pow_zero, one_smul]
      exact .refl _
    | succ j ih =>
      intro hj
      let c : Fin n := ⟨j + 1, by omega⟩
      have hins : ({y | y.val < j + 1 + 1} : Finset (Fin n)) =
          insert c ({y | y.val < j + 1} : Finset (Fin n)) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, c]
        omega
      have hcard : #({y | y.val < j + 1} : Finset (Fin n)) = j + 1 := by
        have : ({y | y.val < j + 1} : Finset (Fin n)) = Iio c := by
          ext y
          simp [Fin.lt_def, c]
        rw [this, Fin.card_Iio]
      have h := step ({y | y.val < j + 1} : Finset (Fin n)) c (by simp [c]) ⟨z, by simp [z]⟩ (by
        rw [← hins]
        intro h
        have := h.symm ▸ mem_univ ω
        rw [mem_filter] at this
        omega)
      rw [← hins, hcard] at h
      refine h.trans ?_
      have h' := (ih (by omega)).zsmul ((-1 : ℤ) ^ (1 + (c.val + (j + 1) + k)))
      rw [smul_smul, ← pow_add] at h'
      convert h' using 2
      refine neg_one_pow_congr ?_
      have : (j + 1) * (1 + k) = j * (1 + k) + (1 + k) := by ring
      rw [this]
      simp only [Nat.even_iff, c]
      omega
  have h₂ : ({y | y.val < n - 2 + 1} : Finset (Fin n)) = univ.erase ω := by
    ext y
    rw [mem_filter, mem_erase, hωe]
    simp only [mem_univ, true_and, and_true]
    omega
  have hzω : z ≠ ω := (hωe z).2 (by simp only [z]; omega)
  have hpair : ({z, ω} : Finset (Fin n)) ≠ univ := fun h => by
    have := card_le_two (a := z) (b := ω)
    rw [h, card_univ, Fintype.card_fin] at this
    omega
  have h₃ := step {z} ω (by simpa using hzω.symm) (singleton_nonempty z)
    (by rwa [pair_comm])
  have h₄ := step {ω} z (by simpa using hzω) (singleton_nonempty ω) hpair
  rw [pair_comm, card_singleton] at h₃
  rw [card_singleton] at h₄
  have h₅ : Cohomologous L S (Z {z}) ((-1 : ℤ) ^ (n + 1) • Z {ω}) := by
    have h := ((h₃.symm.trans h₄).zsmul ((-1 : ℤ) ^ (1 + (ω.val + 1 + k))))
    rw [neg_one_pow_smul_self, smul_smul, ← pow_add] at h
    convert h using 2
    refine neg_one_pow_congr ?_
    simp only [Nat.even_iff, z]
    omega
  have h₆ := h₁ (n - 2) (by omega)
  rw [h₂] at h₆
  rw [ha, hb]
  refine h₆.trans ?_
  have h₇ := h₅.zsmul ((-1 : ℤ) ^ ((n - 2) * (1 + k)))
  rw [smul_smul, ← pow_add] at h₇
  convert h₇ using 2
  refine neg_one_pow_congr ?_
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 2 := ⟨n - 2, by omega⟩
  have e₁ : (l + 2 - 2) * (1 + k) + (l + 2 + 1) = l * k + 1 + 2 * (l + 1) := by
    rw [Nat.add_sub_cancel]
    ring
  have e₂ : (l + 2) * k + 1 = l * k + 1 + 2 * k := by ring
  rw [e₁, e₂]
  simp only [Nat.even_iff]
  omega

end Move

end TopComb.JoinComplex
