module

public import TopComb.HomPlus.ArcMoves
public import TopComb.HomPlus.CycleArcs

/-!
# The coboundary of the cocycles for arcs

The cochain `σ_V^S` (`JoinComplex.arcCochain`) belongs to a set `S` of vertices of the cycle `C_m`
and a set `V` of representatives of arcs of `S`. This file determines how its class changes if `S`
is enlarged by a vertex and if a representative moves along its arc.

* `JoinComplex.cut_totalCob_arcCochain`: the part of the coboundary of `σ_V^S` with support
  `S ∪ {w}` is `(-1)^{e} σ_V^{S ∪ {w}}`, where `e = JoinComplex.enlargeExponent n S V w` is the
  number of the vertices of `S` before `w` plus `n` times the number of the vertices of `V` before
  `w`.
* `JoinComplex.arcCochain_eq_zero`: the restriction of `σ_V^{S ∪ {w}}` is zero if `w` unites two
  marked arcs.
* `JoinComplex.cohomologous_arcCochain_sub_one`: the sign if a representative `v` moves to the
  vertex `v - 1`. It is `-1` for `v ≠ 0`, and the exponent `JoinComplex.moveExponent` also describes
  the case `v = 0`.
* `JoinComplex.cohomologous_image_arcRoot`: up to sign the class does not depend on the choice of
  the representatives.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsections 20.3.2 and 20.6.2,
  pp. 356–357 and 370–371.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.JoinComplex

universe u

/-! ### The part of the coboundary that enlarges the support -/

section Enlarge

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W] {M : Type*} [AddCommGroup M]
  {L : JoinComplex V W} {S S' : Finset V} {w : V} {f : (V → Finset W) → M}

/-- The coboundary of a function on the cells with support `S' ∖ {w}`, on the cells with support
`S'`. -/
theorem cut_totalCob_of_supported (hw : w ∈ S') (hf : Supported L (S'.erase w) f) :
    cut L S' (totalCob V W M f) = insertAt L S' w (#· = 1) 1 f := by
  funext η
  by_cases h : η ∈ L ∧ supp η = S'
  swap
  · rw [cut_of_not h, supported_insertAt _ _ _ η h]
  have key : ∀ v, ∀ y ∈ η v, ¬ (v = w ∧ #(η v) = 1) → f (eraseAt η v y) = 0 := by
    intro v y hy hvw
    refine hf _ fun h' => hvw ?_
    have hsupp : ∀ u, u ∈ S' → u ≠ w → (eraseAt η v y u).Nonempty := fun u hu hne =>
      mem_supp.1 (h'.2.symm ▸ mem_erase.2 ⟨hne, hu⟩ : u ∈ supp (eraseAt η v y))
    have hempty : ¬ (eraseAt η v y w).Nonempty := fun hne =>
      notMem_erase w S' (h'.2 ▸ mem_supp.2 hne)
    have hvw : v = w := by
      by_contra hne
      rw [eraseAt_of_ne (Ne.symm hne)] at hempty
      exact hempty (mem_supp.1 (h.2.symm ▸ hw))
    subst hvw
    rw [eraseAt_self, not_nonempty_iff_eq_empty] at hempty
    exact ⟨rfl, by rw [← insert_erase hy, hempty]; rfl⟩
  rw [cut_of_mem h.1 h.2, totalCob_apply]
  by_cases h1 : #(η w) = 1
  · obtain ⟨y, hy⟩ := card_eq_one.1 h1
    rw [insertAt_apply _ h.1 h.2 h1, sum_eq_single w, hy, sum_singleton, joinSign_eq, hy, one_mul]
    · have h₁ : #{x ∈ ({y} : Finset W) | x < y} = 0 := by simp
      have h₂ : eraseAt η w y = clear η w := by
        funext u
        rcases eq_or_ne u w with rfl | hu
        · rw [eraseAt_self, hy, clear_self, erase_singleton]
        · rw [eraseAt_of_ne hu, clear_of_ne hu]
      rw [h₁, pow_zero, one_mul, h₂]
    · intro v _ hv
      exact sum_eq_zero fun y hy => by rw [key v y hy fun h => hv h.1, smul_zero]
    · exact fun h => (h (mem_univ w)).elim
  · rw [insertAt_of_not (P := (#· = 1)) _ h1]
    refine sum_eq_zero fun v _ => sum_eq_zero fun y hy => ?_
    rw [key v y hy fun h => h1 (h.1 ▸ h.2), smul_zero]

end Enlarge

/-! ### Signs -/

section Signs

variable {V : Type} [Fintype V] [LinearOrder V] {n : ℕ} {M : Type*} [AddCommGroup M]
  {L : JoinComplex V (Fin n)} {S S' Q : Finset V} {w : V} {ω : Fin n}

/-- The exponent of the sign of the summand of the coboundary of `σ_Q^S` that belongs to the
additional factor `w`: the number of elements of `S` before `w` plus `n` times the number of
elements of `Q` before `w`. -/
def enlargeExponent (n : ℕ) (S Q : Finset V) (w : V) : ℕ :=
  #{u ∈ S | u < w} + n * #{u ∈ Q | u < w}

theorem neg_one_pow_patternBefore (hn : 2 ≤ n) (hQ : Q ⊆ S) :
    (-1 : ℤ) ^ patternBefore S Q (fun _ => univ.erase ω) w = (-1) ^ enlargeExponent n S Q w := by
  have h : patternBefore S Q (fun _ => univ.erase ω) w =
      #{u ∈ S | u < w} + (n - 2) * #{u ∈ Q | u < w} := by
    have h₁ : #{u ∈ S | u < w} = ∑ u with u < w, if u ∈ S then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_filter]
      congr 1
      ext u
      simp [and_comm]
    have h₂ : #{u ∈ Q | u < w} = ∑ u with u < w, if u ∈ Q then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_filter]
      congr 1
      ext u
      simp [and_comm]
    rw [h₁, h₂, mul_sum, ← sum_add_distrib, patternBefore]
    refine sum_congr rfl fun u _ => ?_
    rw [card_univ_erase, Fintype.card_fin]
    by_cases hu : u ∈ Q
    · rw [ite_eq_left hu, ite_eq_left (hQ hu), ite_eq_left hu]
      omega
    · rw [ite_eq_right hu, ite_eq_right hu, mul_zero, add_zero]
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 2 := ⟨n - 2, by omega⟩
  rw [h, enlargeExponent, Nat.add_sub_cancel]
  refine neg_one_pow_congr ?_
  rw [add_mul, ← add_assoc]
  simp only [Nat.even_iff]
  omega

/-- **The coboundary of `σ_Q^S`** on the cells with one more factor `w`: it is `± σ_Q^{S ∪ w}`, with
an explicit sign. This holds for the cochains, not only for the cohomology classes. -/
theorem cut_totalCob_arcCochain (hn : 2 ≤ n) (hw : w ∉ S) (hQ : Q ⊆ S) (x : M) :
    cut L (insert w S) (totalCob V (Fin n) M (arcCochain L S ω Q x)) =
      (-1 : ℤ) ^ enlargeExponent n S Q w • arcCochain L (insert w S) ω Q x := by
  have h : (insert w S).erase w = S := erase_insert hw
  have h₁ := cut_totalCob_of_supported (L := L) (mem_insert_self w S)
    (f := arcCochain L S ω Q x) (by rw [h]; exact supported_arcCochain Q x)
  have h₂ := insertAt_one_patternCochain (L := L) (L' := L) (φ := fun _ => univ.erase ω)
    (mem_insert_self w S) (h.symm ▸ hQ) (fun η hη _ => L.lower (clear_le η w) hη) x
  rw [h, neg_one_pow_patternBefore hn hQ] at h₂
  exact h₁.trans h₂

end Signs

/-! ### The change of representatives on the cycle -/

section Cycle

variable {m : ℕ} [NeZero m] {n : ℕ} {M : Type*} [AddCommGroup M] {S V Q : Finset (Fin m)}
  {v w : Fin m} {ω : Fin n}

theorem disjoint_of_mem_cyclePlus (hm : 2 ≤ m) {η : Fin m → Finset (Fin n)}
    (h : η ∈ cyclePlus m (Fin n)) : Disjoint (η (v - 1)) (η v) := by
  have := (mem_cyclePlus hm).1 h (v - 1)
  rwa [sub_add_cancel] at this

theorem ne_univ_of_mem_cyclePlus (hm : 2 ≤ m) {η : Fin m → Finset (Fin n)}
    (h : η ∈ cyclePlus m (Fin n)) (hS : supp η = S) (hv : v - 1 ∈ S ∨ v + 1 ∈ S) :
    η v ≠ univ := by
  intro h'
  rcases hv with hv | hv
  · have := disjoint_of_mem_cyclePlus (v := v) hm h
    rw [h'] at this
    obtain ⟨y, hy⟩ := mem_supp.1 (hS.symm ▸ hv)
    exact disjoint_left.1 this hy (mem_univ y)
  · have := (mem_cyclePlus hm).1 h v
    rw [h'] at this
    obtain ⟨y, hy⟩ := mem_supp.1 (hS.symm ▸ hv)
    exact disjoint_left.1 this (mem_univ y) hy

/-- The cochain `σ_Q^S` is zero if `Q` contains two adjacent vertices. -/
theorem arcCochain_eq_zero (hm : 2 ≤ m) (hn : 3 ≤ n) (hv : v ∈ Q) (hv' : v - 1 ∈ Q) (x : M) :
    arcCochain (cyclePlus m (Fin n)) S ω Q x = 0 := by
  funext η
  by_cases h : η ∈ cyclePlus m (Fin n) ∧ supp η = S
  swap
  · exact supported_arcCochain Q x η h
  refine patternCochain_of_not x fun h' => ?_
  have hd := disjoint_of_mem_cyclePlus (v := v) hm h.1
  rw [h'.1 v hv, h'.1 _ hv', disjoint_self, bot_eq_empty] at hd
  have := card_univ_erase ω
  rw [show univ.erase ω = ∅ from hd, card_empty, Fintype.card_fin] at this
  omega

/-- The exponent of the sign for the change of the representative `v` to `v - 1`. -/
def moveExponent (n : ℕ) (S Q : Finset (Fin m)) (v : Fin m) : ℕ :=
  if v = 0 then n * sizeBetween n S Q 0 (0 - 1) + 1 else 1

/-- **The sign for the change of the vertex representative `0` to `m - 1`** in terms of the number
`#Q + 1` of the marked arcs and of the number of the elements of `S` different from `0` and `m - 1`.
-/
theorem neg_one_pow_moveExponent_zero (hm : 2 ≤ m) (hn : 2 ≤ n) (hQ : Q ⊆ S) (h0 : (0 : Fin m) ∉ Q)
    (h1 : (0 - 1 : Fin m) ∉ Q) :
    (-1 : ℤ) ^ moveExponent n S Q 0 =
      (-1) ^ (n * (#Q + 1) + n * #{u ∈ S | 0 < u ∧ u < 0 - 1} + n + 1) := by
  have h₂ : sizeBetween n S Q 0 (0 - 1) = #{u ∈ S | 0 < u ∧ u < 0 - 1} + (n - 2) * #Q := by
    have hQ' : #Q = ∑ u : Fin m with 0 < u ∧ u < 0 - 1, if u ∈ Q then 1 else 0 := by
      rw [sum_boole, filter_filter, Nat.cast_id]
      refine congrArg card (ext fun u => ?_)
      rw [mem_filter, and_iff_right (mem_univ u)]
      refine ⟨fun hu => ⟨⟨Fin.pos_iff_ne_zero.2 fun h => h0 (h ▸ hu), ?_⟩, hu⟩, fun h => h.2⟩
      have h₃ : u ≠ 0 - 1 := fun h => h1 (h ▸ hu)
      have h₄ : (0 - 1 : Fin m).val = m - 1 := by
        rw [zero_sub, Fin.val_neg', Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m),
          Nat.mod_eq_of_lt (by omega)]
      rw [Fin.lt_def]
      have := Fin.val_ne_of_ne h₃
      omega
    have hS' : #{u ∈ S | 0 < u ∧ u < 0 - 1} =
        ∑ u : Fin m with 0 < u ∧ u < 0 - 1, if u ∈ S then 1 else 0 := by
      rw [sum_boole, filter_filter, Nat.cast_id]
      refine congrArg card (ext fun u => ?_)
      rw [mem_filter, mem_filter, and_iff_right (mem_univ u), and_comm]
    rw [sizeBetween, hS', hQ', mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ Q
    · rw [ite_eq_left hu, ite_eq_left (hQ hu), ite_eq_left hu]
      omega
    · rw [ite_eq_right hu, ite_eq_right hu, mul_zero, add_zero]
  rw [moveExponent, ite_eq_left rfl, h₂]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  generalize #{u ∈ S | 0 < u ∧ u < 0 - 1} = b
  generalize #Q = a
  refine neg_one_pow_congr ?_
  simp only [Nat.even_add, Nat.even_mul, even_two, Nat.not_even_one]
  tauto

/-- **The change of the vertex representative** `v` of an arc to `v - 1`. The sign is `-1` for `v ≠
0`. For `v = 0` it depends on `n` and on the numbers of elements of `S` and `Q`. -/
theorem cohomologous_arcCochain_sub_one (hm : 2 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n)
    (hv : v ∈ S) (hv' : v - 1 ∈ S) (hvQ : v ∉ Q) (hvQ' : v - 1 ∉ Q)
    (hQ : ∀ u ∈ Q, u - 1 ∈ S ∨ u + 1 ∈ S) (x : M) :
    Cohomologous (cyclePlus m (Fin n)) S (arcCochain (cyclePlus m (Fin n)) S ω (insert v Q) x)
      ((-1 : ℤ) ^ moveExponent n S Q v •
        arcCochain (cyclePlus m (Fin n)) S ω (insert (v - 1) Q) x) := by
  have hQ' : ∀ η ∈ cyclePlus m (Fin n), supp η = S → ∀ u ∈ Q, η u ≠ univ :=
    fun η hη hS u hu => ne_univ_of_mem_cyclePlus hm hη hS (hQ u hu)
  by_cases h : v = 0
  · subst h
    have hlt : (0 : Fin m) < 0 - 1 := by
      rw [Fin.pos_iff_ne_zero, Ne, sub_eq_zero]
      exact (fin_one_ne_zero hm).symm
    rw [moveExponent, ite_eq_left rfl]
    exact cohomologous_arcCochain hn hω hlt hv hv' hvQ hvQ'
      (fun η hη _ => (disjoint_of_mem_cyclePlus hm hη).symm) hQ' x
  · have hval : (v - 1).val = v.val - 1 := Fin.val_sub_one_of_ne_zero h
    have hpos : 0 < v.val := Nat.pos_of_ne_zero fun h' => h (Fin.ext h')
    have hlt : v - 1 < v := by
      rw [Fin.lt_def, hval]
      omega
    have h₀ : sizeBetween n S Q (v - 1) v = 0 := by
      refine sum_eq_zero fun u hu => ?_
      have := (mem_filter.1 hu).2
      rw [Fin.lt_def, Fin.lt_def, hval] at this
      omega
    have h₁ := (cohomologous_arcCochain (L := cyclePlus m (Fin n)) (Q := Q) hn hω hlt hv' hv hvQ'
        hvQ
      (fun η hη _ => disjoint_of_mem_cyclePlus hm hη) hQ' x).zsmul ((-1 : ℤ) ^ 1)
    rw [h₀, mul_zero, zero_add, neg_one_pow_smul_self] at h₁
    rw [moveExponent, ite_eq_right h]
    exact h₁.symm

/-- The change of a representative `v` to the first vertex `r` of its arc, if the other
representatives are left ends. The class is zero if `r` is another representative. The sign does not
depend on the coefficients. -/
theorem cohomologous_arcRoot (hm : 2 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n) (hS : S ≠ univ)
    (hQ : Q ⊆ leftEnds S) (hv : v ∈ S) (hvQ : v ∉ Q) :
    (arcRoot S v ∈ Q → ∀ (M : Type u) [AddCommGroup M] (x : M),
      Cohomologous (cyclePlus m (Fin n)) S
        (arcCochain (cyclePlus m (Fin n)) S ω (insert v Q) x) 0) ∧
    (arcRoot S v ∉ Q → ∃ s : ℕ, ∀ (M : Type u) [AddCommGroup M] (x : M),
      Cohomologous (cyclePlus m (Fin n)) S
        (arcCochain (cyclePlus m (Fin n)) S ω (insert v Q) x)
        ((-1 : ℤ) ^ s • arcCochain (cyclePlus m (Fin n)) S ω (insert (arcRoot S v) Q) x)) := by
  have hQ' : ∀ u ∈ Q, u - 1 ∈ S ∨ u + 1 ∈ S := fun u hu => Or.inr (mem_leftEnds.1 (hQ hu)).2.2
  revert hvQ
  refine arc_induction hS (P := fun v => v ∉ Q → (arcRoot S v ∈ Q → ∀ (M : Type u) [AddCommGroup M]
    (x : M), Cohomologous (cyclePlus m (Fin n)) S
      (arcCochain (cyclePlus m (Fin n)) S ω (insert v Q) x) 0) ∧
    (arcRoot S v ∉ Q → ∃ s : ℕ, ∀ (M : Type u) [AddCommGroup M] (x : M),
      Cohomologous (cyclePlus m (Fin n)) S
        (arcCochain (cyclePlus m (Fin n)) S ω (insert v Q) x)
        ((-1 : ℤ) ^ s • arcCochain (cyclePlus m (Fin n)) S ω (insert (arcRoot S v) Q) x)))
    (fun v _ h hvQ => ?_) (fun v hv h ih hvQ => ?_) hv
  · rw [arcRoot_of_notMem h]
    refine ⟨fun h => absurd h hvQ, fun _ => ⟨0, fun M _ x => ?_⟩⟩
    rw [pow_zero, one_smul]
    exact .refl _
  · rw [arcRoot_of_mem hS h]
    by_cases h' : v - 1 ∈ Q
    · rw [arcRoot_of_mem_leftEnds (hQ h')]
      refine ⟨fun _ M _ x => ?_, fun h => absurd h' h⟩
      rw [arcCochain_eq_zero hm hn (mem_insert_self v Q) (mem_insert_of_mem h')]
      exact .refl _
    · obtain ⟨ih₁, ih₂⟩ := ih h'
      refine ⟨fun hr M _ x => ?_, fun hr => ?_⟩
      · refine (cohomologous_arcCochain_sub_one hm hn hω hv h hvQ h' hQ' x).trans ?_
        have := (ih₁ hr M x).zsmul ((-1 : ℤ) ^ moveExponent n S Q v)
        rwa [smul_zero] at this
      · obtain ⟨s, hs⟩ := ih₂ hr
        refine ⟨moveExponent n S Q v + s, fun M _ x => ?_⟩
        refine (cohomologous_arcCochain_sub_one hm hn hω hv h hvQ h' hQ' x).trans ?_
        rw [pow_add, mul_smul]
        exact (hs M x).zsmul _

/-- **The class of `σ_V^{S ∪ w}` for a set `V` of left ends of `S`.** Either two of the
representatives lie in one arc of `S ∪ w`, and the class is zero, or the class is `±` the class for
the left ends of the arcs that contain the representatives. The sign does not depend on the
coefficients. -/
theorem cohomologous_image_arcRoot (hm : 2 ≤ m) (hn : 3 ≤ n) (hω : ω.val + 1 = n)
    (hS : insert w S ≠ univ) (hV : V ⊆ leftEnds S) :
    (#(V.image (arcRoot (insert w S))) ≠ #V → ∀ (M : Type u) [AddCommGroup M] (x : M),
      Cohomologous (cyclePlus m (Fin n)) (insert w S)
        (arcCochain (cyclePlus m (Fin n)) (insert w S) ω V x) 0) ∧
    (#(V.image (arcRoot (insert w S))) = #V → ∃ s : ℕ, ∀ (M : Type u) [AddCommGroup M] (x : M),
      Cohomologous (cyclePlus m (Fin n)) (insert w S)
        (arcCochain (cyclePlus m (Fin n)) (insert w S) ω V x) ((-1 : ℤ) ^ s •
          arcCochain (cyclePlus m (Fin n)) (insert w S) ω (V.image (arcRoot (insert w S))) x)) := by
  set T := insert w S with hT
  have hfix : ∀ u ∈ V, u - 1 ≠ w → u ∈ leftEnds T := fun u hu huw => by
    obtain ⟨h₁, h₂, h₃⟩ := mem_leftEnds.1 (hV hu)
    exact mem_leftEnds.2 ⟨mem_insert_of_mem h₁, fun h => (mem_insert.1 h).elim huw h₂,
      mem_insert_of_mem h₃⟩
  by_cases hw : w + 1 ∈ V
  · set v := w + 1 with hv
    set Q := V.erase v with hQ
    have hVQ : V = insert v Q := (insert_erase hw).symm
    have hvQ : v ∉ Q := notMem_erase _ _
    have hQT : Q ⊆ leftEnds T := fun u hu => hfix u (mem_of_mem_erase hu) fun h =>
      ne_of_mem_erase hu (by rw [hv, ← h, sub_add_cancel])
    have himQ : Q.image (arcRoot T) = Q :=
      (image_congr fun u hu => arcRoot_of_mem_leftEnds (hQT hu)).trans image_id'
    have him : V.image (arcRoot T) = insert (arcRoot T v) Q := by
      rw [hVQ, image_insert, himQ]
    have hvT : v ∈ T := mem_insert_of_mem (leftEnds_subset S (hV hw))
    have hcard : #V = #Q + 1 := by rw [hVQ, card_insert_of_notMem hvQ]
    obtain ⟨h₁, h₂⟩ := cohomologous_arcRoot.{u} hm hn hω hS hQT hvT hvQ
    rw [him, ← hVQ] at *
    by_cases hr : arcRoot T v ∈ Q
    · refine ⟨fun _ => h₁ hr, fun h => ?_⟩
      rw [insert_eq_of_mem hr, hcard] at h
      omega
    · exact ⟨fun h => (h (by rw [card_insert_of_notMem hr, hcard])).elim, fun _ => h₂ hr⟩
  · have him : V.image (arcRoot T) = V := (image_congr fun u hu => arcRoot_of_mem_leftEnds
      (hfix u hu fun h => hw (by rwa [← h, sub_add_cancel]))).trans image_id'
    rw [him]
    refine ⟨fun h => (h rfl).elim, fun _ => ⟨0, fun M _ x => ?_⟩⟩
    rw [pow_zero, one_smul]
    exact .refl _

end Cycle

end TopComb.JoinComplex
