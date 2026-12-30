module

public import TopComb.ShatterHelly.AlgHigh

/-!
# The bound on the weights for open sets

In the squarefree total exponent vectors the Koszul complex of all variables is the signed total
Čech complex of the diagram. With `CechExact` this gives the vanishing of its homology in all
weights `h + j > d` (`acyclic_kos_var_of_cech`). By the lemma on weights the same bound holds for
the Koszul complex of linear forms `ℓ 0, …, ℓ (t - 1)` with the spanning property
(`acyclic_kos_of_cech`). The forms are not extended to a basis. The variables are added to the
forms `ℓ`, and the order of the forms does not matter.
-/

@[expose] public section

open Finset

namespace TopComb.ShatterHelly

open TopComb.AlgebraicHelly TopComb.AlgebraicHelly.SubchainDiagram

universe u v

variable {K : Type u} [Field K] {n : ℕ}
variable {E : ℕ → Type v} [∀ q, AddCommGroup (E q)] [∀ q, Module K (E q)]
variable {bd : ∀ q, E (q + 1) →ₗ[K] E q}

/-- The exponent vector of a set. -/
def ind (W : Finset (Fin n)) : Fin n → ℕ := fun k => if k ∈ W then 1 else 0

theorem msupp_ind (W : Finset (Fin n)) : msupp (ind W) = W := by
  ext k
  simp [ind]

theorem sum_ind (W : Finset (Fin n)) : ∑ k, ind W k = W.card := by simp [ind]

theorem ind_add_single {W : Finset (Fin n)} {i : Fin n} (hi : i ∉ W) :
    ind W + Pi.single i 1 = ind (insert i W) := by
  funext k
  rcases eq_or_ne k i with rfl | h <;> simp [ind, *]

/-- A set of labels as a set of natural numbers. -/
abbrev toNatSet (W : Finset (Fin n)) : Finset ℕ := W.map Fin.valEmbedding

theorem mem_toNatSet {W : Finset (Fin n)} {i : Fin n} : (i : ℕ) ∈ toNatSet W ↔ i ∈ W := by
  simp [toNatSet, Fin.val_inj]

theorem toNatSet_subset (W : Finset (Fin n)) : toNatSet W ⊆ range n := by
  intro i hi
  obtain ⟨k, -, rfl⟩ := mem_map.mp hi
  simp

theorem toNatSet_erase (W : Finset (Fin n)) (i : Fin n) :
    (toNatSet W).erase i = toNatSet (W.erase i) :=
  (map_erase Fin.valEmbedding W i).symm

/-- The sign by which the summand of `W` in the Koszul complex is multiplied. -/
def cechTwist (K : Type u) [Field K] (T W : Finset (Fin n)) : K :=
  ((-1) ^ T.card) ^ (T \ W).card * ∏ k ∈ T \ W, cechSign K k T

theorem neg_one_pow_mul_self (k : ℕ) : (-1 : K) ^ k * (-1) ^ k = 1 := by
  rw [← mul_pow]
  simp

theorem cechTwist_mul_self (T W : Finset (Fin n)) : cechTwist K T W * cechTwist K T W = 1 := by
  rw [cechTwist, mul_mul_mul_comm, ← mul_pow, neg_one_pow_mul_self, one_pow, one_mul,
    ← prod_mul_distrib]
  exact prod_eq_one fun k _ => neg_one_pow_mul_self _

theorem cechSign_eq (i : Fin n) {T W : Finset (Fin n)} (hW : W ⊆ T) :
    cechSign K i T = cechSign K i W * kosSign K i (toNatSet (T \ W)) := by
  have h1 : ((toNatSet (T \ W)).filter (· < (i : ℕ))).card = ((T \ W).filter (· < i)).card := by
    rw [toNatSet, filter_map, card_map]
    rfl
  rw [cechSign, cechSign, kosSign, h1, ← pow_add, ← card_union_of_disjoint
    (disjoint_filter_filter disjoint_sdiff), ← filter_union, union_sdiff_of_subset hW]

theorem cechTwist_mul_kosSign {T W : Finset (Fin n)} (hW : W ⊆ T) {i : Fin n} (hi : i ∈ T \ W) :
    cechTwist K T W * kosSign K i (toNatSet (T \ W)) =
      (-1) ^ T.card * cechSign K i W * cechTwist K T (insert i W) := by
  have h1 : T \ insert i W = (T \ W).erase i := by
    ext k
    simp only [mem_sdiff, mem_insert, mem_erase]
    tauto
  rw [cechTwist, cechTwist, h1, ← mul_prod_erase _ _ hi, ← card_erase_add_one hi, pow_succ,
    cechSign_eq i hW]
  linear_combination ((-1) ^ T.card) ^ ((T \ W).erase i).card * (-1) ^ T.card * cechSign K i W *
    (∏ k ∈ (T \ W).erase i, cechSign K k T) * kosSign_mul_self (K := K) i (toNatSet (T \ W))

/-- The Čech cochain, up to signs, of a family in the Koszul complex. -/
noncomputable def cechOf (T : Finset (Fin n)) (v : Fam n E) (W : Finset (Fin n)) (q : ℕ) : E q :=
  cechTwist K T W • v (toNatSet (T \ W)) (ind W) q

/-- The differential of the Koszul complex in the total exponent vector `ind T` is that of the
signed total Čech complex, up to a sign that depends only on the summand. -/
theorem cech_varD (bd : ∀ q, E (q + 1) →ₗ[K] E q) {T W : Finset (Fin n)} (hW : W ⊆ T)
    (v : Fam n E) (q : ℕ) :
    (-1 : K) ^ W.card • bd q (cechOf (K := K) T v W (q + 1)) +
        ∑ i ∈ T \ W, cechSign K i W • cechOf (K := K) T v (insert i W) q =
      ((-1) ^ T.card * cechTwist K T W) • varD bd v (toNatSet (T \ W)) (ind W) q := by
  have hs : (-1 : K) ^ T.card = (-1) ^ W.card * (-1) ^ (T \ W).card := by
    rw [← pow_add, ← card_sdiff_add_card_eq_card hW, add_comm]
  rw [varD, smul_add, card_map, cechOf, map_smul, smul_smul, smul_smul]
  congr 1
  · congr 1
    rw [hs]
    linear_combination (-(-1) ^ W.card * cechTwist K T W) *
      neg_one_pow_mul_self (K := K) (T \ W).card
  · rw [smul_sum]
    simp only [mem_toNatSet, smul_ite, smul_zero]
    rw [← sum_filter]
    have h1 : univ.filter (· ∈ T \ W) = T \ W := by ext; simp
    rw [h1]
    refine sum_congr rfl fun i hi => ?_
    have h2 : T \ insert i W = (T \ W).erase i := by
      ext k
      simp only [mem_sdiff, mem_insert, mem_erase]
      tauto
    rw [cechOf, toNatSet_erase, ind_add_single (mem_sdiff.mp hi).2, h2, smul_smul, smul_smul,
      mul_assoc, cechTwist_mul_kosSign hW hi]
    congr 1
    linear_combination (-cechSign K i W * cechTwist K T (insert i W)) *
      neg_one_pow_mul_self (K := K) T.card

/-- The family of all nonempty sets of labels. -/
abbrev nonemptySets (n : ℕ) : Set (Finset (Fin n)) := {S | S.Nonempty}

theorem ordConnected_nonemptySets : (nonemptySets n).OrdConnected :=
  ⟨fun _ hA _ _ _ hB => Finset.Nonempty.mono hB.1 hA⟩

theorem varD_eq_zero {V : Diagram n bd} {𝒮 : Set (Finset (Fin n))} {h j : ℤ} {u : Fam n E}
    (hu : ∀ I ⊆ range n, u I ∈ baseG V 𝒮 (h + 1 + I.card) (j - I.card)) {I : Finset ℕ}
    (hI : I ⊆ range n) (a : Fin n → ℕ) {q : ℕ} (hq : (q : ℤ) ≠ h + I.card) :
    varD bd u I a q = 0 := by
  have h1 : u I a (q + 1) = 0 := by
    by_contra h1
    have := ((hu I hI a (q + 1)).2 h1).1
    push_cast at this
    omega
  rw [varD, h1, map_zero, smul_zero, zero_add]
  refine sum_eq_zero fun i _ => ?_
  split_ifs with hi
  · have h2 : u (I.erase i) (a + Pi.single i 1) q = 0 := by
      by_contra h2
      have := ((hu (I.erase i) ((erase_subset _ _).trans hI) _ q).2 h2).1
      rw [← card_erase_add_one hi] at hq
      push_cast at this hq
      omega
    rw [h2, smul_zero]
  · rfl

variable (hbd : ∀ q x, bd q (bd (q + 1) x) = 0) (V : Diagram n bd)

theorem exists_of_cech {d : ℕ} (hC : CechExact V d) {h j : ℤ} (hd : (d : ℤ) < h + j)
    (T : Finset (Fin n)) (hT : T.Nonempty) (hj : (T.card : ℤ) = j) (v : Fam n E)
    (hv : ∀ I, v I ∈ baseG V (nonemptySets n) (h + I.card) (j - I.card))
    (hD : ∀ I ⊆ range n, ∀ a, msupp a ∈ nonemptySets n → ∀ q, varD bd v I a q = 0) :
    ∃ u : Fam n E, (∀ I ⊆ range n, u I ∈ baseG V (nonemptySets n) (h + 1 + I.card) (j - I.card)) ∧
      ∀ I ⊆ range n, ∀ a, msupp a ∈ nonemptySets n → tot I a = ind T →
        ∀ q, varD bd u I a q = v I a q := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = h + j - 1 := ⟨(h + j - 1).toNat, by omega⟩
  have hI (W : Finset (Fin n)) : (toNatSet (T \ W)).card = (T \ W).card := card_map _
  have hWT {W : Finset (Fin n)} (hW : W ⊆ T) : (T \ W).card + W.card = T.card :=
    card_sdiff_add_card_eq_card hW
  obtain ⟨b, hb1, hb2⟩ := hC T hT m (by omega) (cechOf (K := K) T v) (fun W hW hW0 q hq => by
      have := (hv (toNatSet (T \ W)) (ind W) q).1
      rw [msupp_ind] at this
      exact Submodule.smul_mem _ _ this) (fun W hW hW0 q hq => by
      rw [cech_varD bd hW, hD _ (toNatSet_subset _) _ (by rw [msupp_ind]; exact hW0), smul_zero])
  let u : Fam n E := fun I a q =>
    if msupp a ⊆ T ∧ I = toNatSet (T \ msupp a) ∧ a = ind (msupp a) ∧ (msupp a).Nonempty ∧
      q + (msupp a).card = m + 2 then
      ((-1) ^ T.card * cechTwist K T (msupp a)) • b (msupp a) q else 0
  have hu : ∀ I ⊆ range n, u I ∈ baseG V (nonemptySets n) (h + 1 + I.card) (j - I.card) := by
    intro I _ a q
    by_cases h1 : msupp a ⊆ T ∧ I = toNatSet (T \ msupp a) ∧ a = ind (msupp a) ∧
      (msupp a).Nonempty ∧ q + (msupp a).card = m + 2
    · simp only [u, ite_eq_left h1]
      obtain ⟨h2, h3, h4, h5, h6⟩ := h1
      refine ⟨Submodule.smul_mem _ _ (hb1 _ h2 h5 q h6), fun _ => ?_⟩
      have h7 := hWT h2
      have h8 : ∑ i, a i = (msupp a).card := by
        rw [h4, sum_ind, msupp_ind]
      have h9 : I.card = (T \ msupp a).card := by rw [h3, hI]
      rw [h8, h9]
      exact ⟨by omega, by omega, h5⟩
    · simp only [u, ite_eq_right h1]
      exact ⟨zero_mem _, fun h => (h rfl).elim⟩
  refine ⟨u, hu, fun I hIn a ha hab q => ?_⟩
  have h2 : msupp a ⊆ T := by
    intro k hk
    by_contra h3
    have := congrFun hab k
    simp only [tot, ind, h3, ite_false] at this
    exact mem_msupp.mp hk (by omega)
  have h4 : a = ind (msupp a) := by
    funext k
    have h3 := congrFun hab k
    simp only [tot, ind] at h3
    simp only [ind, mem_msupp]
    split_ifs at h3 ⊢ <;> omega
  have h5 : I = toNatSet (T \ msupp a) := by
    ext i
    constructor
    · intro hi
      have hin : i < n := Finset.mem_range.mp (hIn hi)
      refine mem_toNatSet (i := ⟨i, hin⟩).mpr ?_
      have h3 := congrFun hab ⟨i, hin⟩
      simp only [tot, ind, hi, ite_true] at h3
      rw [mem_sdiff, mem_msupp]
      split_ifs at h3 with h6
      · exact ⟨h6, by omega⟩
    · intro hi
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hi
      rw [mem_sdiff, mem_msupp, not_not] at hk
      have h3 := congrFun hab k
      simp only [tot, ind, hk.1, hk.2, ite_true] at h3
      by_contra h6
      rw [ite_eq_right (show (k : ℕ) ∉ I from h6)] at h3
      omega
  generalize hW : msupp a = W at *
  subst h4 h5
  have h7 := hWT h2
  by_cases hq : q + W.card = m + 1
  · have h8 : ∀ W' ⊆ T, W'.Nonempty → ∀ q', q' + W'.card = m + 2 →
        cechOf (K := K) T u W' q' = (-1 : K) ^ T.card • b W' q' := by
      intro W' h1 h2 q' h3
      have h4 : msupp (ind W') ⊆ T ∧ toNatSet (T \ W') = toNatSet (T \ msupp (ind W')) ∧
          ind W' = ind (msupp (ind W')) ∧ (msupp (ind W')).Nonempty ∧
          q' + (msupp (ind W')).card = m + 2 := by
        rw [msupp_ind]
        exact ⟨h1, rfl, rfl, h2, h3⟩
      simp only [cechOf, u, ite_eq_left h4]
      rw [smul_smul, msupp_ind]
      congr 1
      linear_combination (-1) ^ T.card * cechTwist_mul_self (K := K) T W'
    have h9 := cech_varD bd h2 u q
    rw [h8 W h2 ha (q + 1) (by omega), sum_congr rfl fun i hi => by
      rw [h8 (insert i W) (insert_subset (mem_sdiff.mp hi).1 h2) (insert_nonempty _ _) q (by
        rw [card_insert_of_notMem (mem_sdiff.mp hi).2]; omega), smul_comm], ← smul_sum,
      map_smul, smul_comm, ← smul_add, hb2 W h2 ha q hq, cechOf, smul_smul] at h9
    have h10 : (-1 : K) ^ T.card * cechTwist K T W ≠ 0 := by
      intro h0
      have h11 := cechTwist_mul_self (K := K) T W
      have h12 := neg_one_pow_mul_self (K := K) T.card
      rcases mul_eq_zero.mp h0 with h | h
      · rw [h, zero_mul] at h12
        exact zero_ne_one h12
      · rw [h, zero_mul] at h11
        exact zero_ne_one h11
    exact (smul_right_injective _ h10 h9).symm
  · have h8 : (q : ℤ) ≠ h + (toNatSet (T \ W)).card := by
      rw [hI]
      omega
    rw [varD_eq_zero hu (toNatSet_subset _) _ h8]
    by_contra h9
    exact h8 ((hv _ _ q).2 (Ne.symm h9)).1

/-- **The weights for all variables.** If the signed total Čech complexes of a diagram have no
homology in total degrees at least `d`, then the homology of the Koszul complex of all variables
vanishes in the weights `h + j > d`. -/
theorem acyclic_kos_var_of_cech {d : ℕ} (hC : CechExact V d) {h j : ℤ} (hd : (d : ℤ) < h + j) :
    (kos (varForm K n) n (base hbd V (nonemptySets n) ordConnected_nonemptySets)).Acyclic h j := by
  refine acyclic_kos_var hbd V _ fun b hb v hv hD => ?_
  by_cases h1 : ∃ i, 2 ≤ b i
  · obtain ⟨i, hi⟩ := h1
    exact exists_of_two_le V b i hi v hv hD
  · push Not at h1
    have h2 : b = ind (msupp b) := by
      funext k
      have := h1 k
      simp only [ind, mem_msupp]
      split_ifs <;> omega
    rcases (msupp b).eq_empty_or_nonempty with h3 | h3
    · refine ⟨0, fun _ _ => zero_mem _, fun I _ a ha hab q => ?_⟩
      obtain ⟨k, hk⟩ := ha
      have h4 := congrFun hab k
      have h5 : b k = 0 := by
        by_contra h5
        have h6 := mem_msupp.mpr h5
        simp [h3] at h6
      rw [tot_apply, h5] at h4
      exact absurd h4 (by have := mem_msupp.mp hk; omega)
    · have h4 : ((msupp b).card : ℤ) = j := by
        rw [← hb, ← sum_ind, ← h2]
      obtain ⟨u, hu1, hu2⟩ := exists_of_cech V hC hd (msupp b) h3 h4 v hv hD
      exact ⟨u, hu1, fun I hI a ha hab q => hu2 I hI a ha (hab.trans h2) q⟩

/-- If the homology of the diagram vanishes in degrees at least `d` at all nonempty sets, then so
does that of its graded complex. -/
theorem acyclic_base {d : ℕ}
    (hE : ∀ S : Finset (Fin n), S.Nonempty → ∀ q, d ≤ q →
      V.cycleSpace S q ≤ V.boundarySpace S q) (h j : ℤ) (hd : (d : ℤ) ≤ h) :
    (base hbd V (nonemptySets n) ordConnected_nonemptySets).Acyclic h j := by
  classical
  intro x hx hD
  have hx' : ∀ a q, (x : (Fin n → ℕ) → ∀ q, E q) a q ∈ V.V (msupp a) q ∧ _ := hx
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, (p : ℤ) = h := ⟨h.toNat, by omega⟩
  have H : ∀ a : Fin n → ℕ, ∃ y ∈ V.V (msupp a) (p + 1),
      bd p y = (x : (Fin n → ℕ) → ∀ q, E q) a p ∧
        ((x : (Fin n → ℕ) → ∀ q, E q) a p = 0 → y = 0) := by
    intro a
    by_cases h1 : (x : (Fin n → ℕ) → ∀ q, E q) a p = 0
    · exact ⟨0, zero_mem _, by rw [map_zero, h1], fun _ => rfl⟩
    · have h2 := ((hx' a p).2 h1).2.2
      have h3 : (x : (Fin n → ℕ) → ∀ q, E q) a p ∈ V.cycleSpace (msupp a) p := by
        refine ⟨(hx' a p).1, ?_⟩
        cases p with
        | zero => exact Submodule.mem_top
        | succ p => exact congrFun (congrFun hD a) p
      obtain ⟨y, hy, hy'⟩ := hE _ h2 p (by exact_mod_cast hd) h3
      exact ⟨y, hy, hy', fun h => (h1 h).elim⟩
  choose y hy1 hy2 hy3 using H
  refine ⟨(fun a => Pi.single (p + 1) (y a) : (Fin n → ℕ) → ∀ q, E q), fun a q => ?_, ?_⟩
  · rcases eq_or_ne q (p + 1) with rfl | hq
    · dsimp only
      rw [Pi.single_eq_same]
      refine ⟨hy1 a, fun h1 => ?_⟩
      have h2 := (hx' a p).2 fun h2 => h1 (hy3 a h2)
      exact ⟨by push_cast; rfl, h2.2⟩
    · dsimp only
      rw [Pi.single_eq_of_ne hq]
      exact ⟨zero_mem _, fun h => (h rfl).elim⟩
  · funext a q
    change bd q ((Pi.single (p + 1) (y a) : ∀ q, E q) (q + 1)) = _
    rcases eq_or_ne q p with rfl | hq
    · rw [Pi.single_eq_same, hy2]
    · rw [Pi.single_eq_of_ne (by omega), map_zero]
      by_contra h1
      have := ((hx' a q).2 (Ne.symm h1)).1
      omega

/-- **The weights for general linear forms.** Let the diagram be zero at the sets with more than
`t` elements, let its homology vanish in degrees at least `d`, and let its signed total Čech
complexes have no homology in total degrees at least `d`. Then the homology of the Koszul complex
of `t` forms with the spanning property vanishes in the weights `h + j > d`. -/
theorem acyclic_kos_of_cech {d t : ℕ} (hC : CechExact V d)
    (hV : ∀ S : Finset (Fin n), t < S.card → ∀ q, V.V S q = ⊥)
    (hE : ∀ S : Finset (Fin n), S.Nonempty → ∀ q, d ≤ q →
      V.cycleSpace S q ≤ V.boundarySpace S q)
    {l : ℕ → Fin n → K} (hl : SpansForms l t) :
    ∀ h j : ℤ, (d : ℤ) < h + j →
      (kos l t (base hbd V (nonemptySets n) ordConnected_nonemptySets)).Acyclic h j := by
  have h0 := ordConnected_nonemptySets (n := n)
  refine GradedComplex.acyclic_of_kos_weight (varForm K n) (w := t) (fun h j hj => ?_) n
    (fun h j hj => ?_)
  · by_cases h1 : (t : ℤ) < j
    · exact acyclic_kos_of_spansForms hbd V hl hV _ h0 h1
    · exact GradedComplex.acyclic_kos_degree l (d := (d : ℤ))
        (fun h j hd => acyclic_base hbd V hE h j hd) t h j (by omega)
  · refine (KosIso.kosKos l (varForm K n) (base hbd V (nonemptySets n) h0) n t).acyclic ?_
    exact GradedComplex.acyclic_kos_weight l
      (fun h j hj => acyclic_kos_var_of_cech hbd V hC hj) t h j hj

end TopComb.ShatterHelly
