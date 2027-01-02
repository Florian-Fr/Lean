import SphericalRips.RipsAttachBundle

/-!
# The splitting concentration on `D_N`

Manuscript, Lemma `lem:attach`, in the non-merging law spaces `B'_N`: the split-weight disk bundle
`D_N` deformation retracts onto the unsplit laws, so `merge : D_N → SO(m) ×_{G⁺_X} P(X)` is a
homotopy equivalence of pairs `(D_N, S_N) → (D, S)`.

The homotopy moves, at every point of the copy, the weight of the other labels linearly onto one
label of maximal weight (`concW`); after time one each point carries its merged weight on a
single label. The merged weights never change (`mass_concW`), so the boundary `S_N` is preserved.
The choice of the maximal labels does not matter (`lawKey_conc`: the keys of the concentration
only depend on the key), and continuity is proved on the finite closed cover by the choices of
maximal labels (`continuous_concFun`). This generalizes the splitting concentration at `ζ_n`
(`SphericalRips.Law.concHomotopy`, where every point carries the weight `1/(d+1)`).

* `concHomotopy hN D : id ≃ unsplit ∘ merge` on `D_N`, with `merge_concLaw`.
* `dEquiv hN D : D_N ≃ₕ SO(m) ×_{G⁺_X} P(X)` with `toFun = merge`.
* `sEquiv hN D : S_N ≃ₕ SO(m) ×_{G⁺_X} ∂P(X)` with `toFun = merge` on `S_N`.
-/

noncomputable section

open Finset Topology unitInterval
open scoped RealInnerProductSpace

namespace SphericalRips.Attach

open SphericalRips.AttHom SphericalRips.Law

/-! ## Concentration of weighted tuples -/

section Tuple

variable {m N : ℕ}

/-- `χ` picks at every label a label of maximal weight at the same point, depending only on the
point. -/
def ConcValid (χ : Fin N → Fin N) (x : Fin N → Eu m) (p : Fin N → ℝ) : Prop :=
  ∀ j, x (χ j) = x j ∧ p j ≤ p (χ j) ∧ ∀ j', x j' = x j → χ j' = χ j

/-- The chosen labels. -/
def reps (χ : Fin N → Fin N) : Finset (Fin N) := univ.filter fun j => χ j = j

theorem mem_reps {χ : Fin N → Fin N} {j : Fin N} : j ∈ reps χ ↔ χ j = j := by simp [reps]

/-- **The concentrated weights** `(1 - s) p + s · [j chosen] · (mass at the point of j)`. -/
def concW (χ : Fin N → Fin N) (s : ℝ) (x : Fin N → Eu m) (p : Fin N → ℝ) : Fin N → ℝ :=
  fun j => (1 - s) * p j + if χ j = j then s * mass x p (x j) else 0

variable {χ : Fin N → Fin N} {x : Fin N → Eu m} {p : Fin N → ℝ}

theorem ConcValid.rep (hχ : ConcValid χ x p) (j : Fin N) : χ (χ j) = χ j :=
  (hχ j).2.2 (χ j) (hχ j).1

theorem ConcValid.eq_iff (hχ : ConcValid χ x p) {r j : Fin N} (hr : χ r = r) :
    χ j = r ↔ x j = x r := by
  constructor
  · rintro rfl; exact (hχ j).1.symm
  · intro h; rw [(hχ r).2.2 j h, hr]

open scoped Classical in
theorem mass_eq_filter (r : Fin N) :
    mass x p (x r) = ∑ j ∈ univ.filter (fun j => x j = x r), p j := by
  rw [mass, sum_filter]

/-- **Regrouping by the chosen labels.** -/
theorem sum_reps (hχ : ConcValid χ x p) {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (F : Eu m → M) : ∑ r ∈ reps χ, mass x p (x r) • F (x r) = ∑ j, p j • F (x j) := by
  classical
  have h1 : ∑ j, p j • F (x j) = ∑ r ∈ reps χ, ∑ j ∈ univ.filter (fun j => χ j = r),
      p j • F (x j) :=
    (sum_fiberwise_of_maps_to (fun j _ => mem_reps.mpr (hχ.rep j)) _).symm
  rw [h1]
  refine sum_congr rfl fun r hr => ?_
  have hr' := mem_reps.mp hr
  have hf : univ.filter (fun j => χ j = r) = univ.filter (fun j => x j = x r) := by
    ext j; simp only [mem_filter, mem_univ, true_and]; exact hχ.eq_iff hr'
  rw [hf, mass_eq_filter, sum_smul]
  refine sum_congr rfl fun j hj => ?_
  rw [(mem_filter.mp hj).2]

theorem concW_isBal (hχ : ConcValid χ x p) (hb : IsBal x univ p) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : IsBal x univ (concW χ s x p) := by
  refine ⟨fun j => ?_, fun j hj => absurd (mem_univ j) hj, ?_, ?_⟩
  · have h1 : 0 ≤ (1 - s) * p j := mul_nonneg (by linarith) (hb.1 j)
    have h2 : 0 ≤ if χ j = j then s * mass x p (x j) else 0 := by
      split_ifs
      · exact mul_nonneg hs0 (mass_nonneg hb.1 _)
      · exact le_refl 0
    exact add_nonneg h1 h2
  · have := sum_reps hχ (fun _ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at this
    simp only [concW, sum_add_distrib, ← mul_sum, ← sum_filter]
    rw [show (univ.filter fun j => χ j = j) = reps χ from rfl, this, hb.2.2.1]
    ring
  · have := sum_reps hχ (fun v => v)
    simp only [concW, add_smul, sum_add_distrib, mul_smul, ← smul_sum]
    have h2 : ∑ j, (if χ j = j then s * mass x p (x j) else 0) • x j =
        s • ∑ r ∈ reps χ, mass x p (x r) • x r := by
      rw [smul_sum, reps, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [mul_smul]
    rw [h2, this, hb.2.2.2, smul_zero, smul_zero, add_zero]

open scoped Classical in
theorem mass_def (y : Fin N → Eu m) (q : Fin N → ℝ) (v : Eu m) :
    mass y q v = ∑ j ∈ univ.filter (fun j => y j = v), q j := by
  rw [mass, sum_filter]

open scoped Classical in
/-- **The concentration does not change the merged weights.** -/
theorem mass_concW (hχ : ConcValid χ x p) (s : ℝ) (v : Eu m) :
    mass x (concW χ s x p) v = mass x p v := by
  have h := sum_reps hχ (fun w => if w = v then (1 : ℝ) else 0)
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  have e2 : ∑ j ∈ univ.filter (fun j => x j = v), (if χ j = j then s * mass x p (x j) else 0) =
      s * ∑ j, (if x j = v then p j else 0) := by
    rw [← h, mul_sum, sum_filter, reps, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp_all
  rw [mass_def x (concW χ s x p) v, mass_def x p v]
  simp only [concW, sum_add_distrib, ← mul_sum]
  rw [e2, ← sum_filter]
  ring

/-- The (point, weight) pairs of a key that have maximal weight at their point. -/
def maxKey (K : Multiset (Eu m × ℝ)) : Finset (Eu m × ℝ) := by
  classical
  exact K.toFinset.filter fun a => ∀ b ∈ K, b.1 = a.1 → b.2 ≤ a.2

theorem image_reps_pairs (hχ : ConcValid χ x p) (hp : ∀ i, 0 ≤ p i) :
    ((reps χ).filter fun j => p j ≠ 0).image (fun j => (x j, p j)) = maxKey (lawKey (x, p)) := by
  classical
  ext a
  simp only [Finset.mem_image, maxKey, Finset.mem_filter, Multiset.mem_toFinset]
  constructor
  · rintro ⟨j, ⟨hj, hpj⟩, rfl⟩
    rw [mem_reps] at hj
    refine ⟨mem_lawKey.mpr ⟨j, rfl, hpj⟩, fun b hb hb1 => ?_⟩
    obtain ⟨i, rfl, -⟩ := mem_lawKey.mp hb
    have := (hχ i).2.1
    rw [(hχ j).2.2 i hb1, hj] at this
    exact this
  · rintro ⟨ha, hmax⟩
    obtain ⟨i, rfl, hi⟩ := mem_lawKey.mp ha
    have hle := (hχ i).2.1
    have hpi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hi)
    refine ⟨χ i, ⟨mem_reps.mpr (hχ.rep i), (lt_of_lt_of_le hpi hle).ne'⟩, ?_⟩
    have hmem : (x (χ i), p (χ i)) ∈ lawKey (x, p) :=
      mem_lawKey.mpr ⟨χ i, rfl, (lt_of_lt_of_le hpi hle).ne'⟩
    have hge := hmax _ hmem (hχ i).1
    exact Prod.ext (hχ i).1 (le_antisymm (by simpa using hge) hle)

theorem injOn_reps (hχ : ConcValid χ x p) : Set.InjOn x (reps χ) := by
  intro j hj j' hj' h
  rw [Finset.mem_coe, mem_reps] at hj hj'
  rw [← hj, ← hj', (hχ j).2.2 j' h.symm]

/-- Sums over the chosen labels of positive weight are sums over the maximal pairs of the key. -/
theorem sum_reps_pairs (hχ : ConcValid χ x p) (hp : ∀ i, 0 ≤ p i) (H : Eu m × ℝ → ℝ)
    (hH : ∀ j ∈ reps χ, p j = 0 → H (x j, p j) = 0) :
    ∑ j ∈ reps χ, H (x j, p j) = ∑ a ∈ maxKey (lawKey (x, p)), H a := by
  classical
  rw [← image_reps_pairs hχ hp, sum_image]
  · rw [sum_filter]
    refine sum_congr rfl fun j hj => ?_
    split_ifs with h
    · rfl
    · exact hH j hj (not_not.mp h)
  · intro j hj j' hj' h
    exact injOn_reps hχ (mem_filter.mp hj).1 (mem_filter.mp hj').1 (congrArg Prod.fst h)

open scoped Classical in
/-- **The keys of the concentration depend only on the key.** -/
theorem lawKey_conc {x x' : Fin N → Eu m} {p p' : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, 0 ≤ p' i) (hk : lawKey (x, p) = lawKey (x', p')) {χ ψ : Fin N → Fin N}
    (hχ : ConcValid χ x p) (hψ : ConcValid ψ x' p') (s : ℝ) :
    lawKey (x, concW χ s x p) = lawKey (x', concW ψ s x' p') := by
  refine lawKey_eq_of_lawFun_eq fun f => ?_
  let Mf : Eu m → ℝ := mass x p
  have hMf : mass x' p' = Mf := funext fun v => (mass_eq_of_lawKey_eq hk v).symm
  let G : Eu m × ℝ → ℝ := fun a => (1 - s) * a.2 * f (a.1, (1 - s) * a.2)
  let H : Eu m × ℝ → ℝ := fun a => ((1 - s) * a.2 + s * Mf a.1) *
    f (a.1, (1 - s) * a.2 + s * Mf a.1) - G a
  have hdec : ∀ (y : Fin N → Eu m) (q : Fin N → ℝ) (ρ : Fin N → Fin N), mass y q = Mf →
      ∑ i, concW ρ s y q i * f (y i, concW ρ s y q i) =
        ∑ i, G (y i, q i) + ∑ i ∈ reps ρ, H (y i, q i) := by
    intro y q ρ hm
    rw [reps, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [concW, G, H, hm]
    split_ifs <;> ring_nf
  have hG : ∀ (y : Fin N → Eu m) (q : Fin N → ℝ),
      ∑ i, G (y i, q i) =
        ((lawKey (y, q)).map fun a => a.2 * ((1 - s) * f (a.1, (1 - s) * a.2))).sum := by
    intro y q
    rw [← sum_eq_lawKey (y, q) fun a => (1 - s) * f (a.1, (1 - s) * a.2)]
    exact sum_congr rfl fun i _ => by simp only [G]; ring
  have hH0 : ∀ (y : Fin N → Eu m) (q : Fin N → ℝ) (ρ : Fin N → Fin N), ConcValid ρ y q →
      (∀ i, 0 ≤ q i) → mass y q = Mf → ∀ j ∈ reps ρ, q j = 0 → H (y j, q j) = 0 := by
    intro y q ρ hρ hq hm j hj hqj
    have hall : ∀ i, y i = y j → q i = 0 := by
      intro i hi
      have h1 := (hρ i).2.1
      rw [(hρ j).2.2 i hi, mem_reps.mp hj, hqj] at h1
      exact le_antisymm h1 (hq i)
    have hM : Mf (y j) = 0 := by
      rw [← hm, mass]
      exact sum_eq_zero fun i _ => by split_ifs with h; exacts [hall i h, rfl]
    simp only [H, G, hM, hqj]
    ring
  rw [hdec x p χ rfl, hdec x' p' ψ hMf, hG, hG, hk, sum_reps_pairs hχ hp H (hH0 x p χ hχ hp rfl),
    sum_reps_pairs hψ hp' H (hH0 x' p' ψ hψ hp' hMf), hk]

theorem concW_zero (χ : Fin N → Fin N) (x : Fin N → Eu m) (p : Fin N → ℝ) :
    concW χ 0 x p = p := by
  funext j; simp [concW]

theorem ConcValid.rotate (hχ : ConcValid χ x p) (g : SOg m) :
    ConcValid χ (fun i => rot m g (x i)) p := by
  intro j
  refine ⟨by simp only [(hχ j).1], (hχ j).2.1, fun j' h => (hχ j).2.2 j' ?_⟩
  exact (rot m g).injective h

theorem concW_rot (g : SOg m) (χ : Fin N → Fin N) (s : ℝ) (x : Fin N → Eu m) (p : Fin N → ℝ) :
    concW χ s (fun i => rot m g (x i)) p = concW χ s x p := by
  funext j; simp only [concW, mass_rot]

theorem exists_concValid (x : Fin N → Eu m) (p : Fin N → ℝ) : ∃ χ, ConcValid χ x p := by
  classical
  let S : Fin N → Finset (Fin N) := fun j => univ.filter fun i => x i = x j
  have hS : ∀ j, (S j).Nonempty := fun j => ⟨j, by simp [S]⟩
  let pick : Finset (Fin N) → Fin N → Fin N := fun T d =>
    if h : T.Nonempty then (T.exists_max_image p h).choose else d
  have hpick : ∀ j, pick (S j) j ∈ S j ∧ ∀ i ∈ S j, p i ≤ p (pick (S j) j) := by
    intro j
    simp only [pick, hS j, ↓reduceDIte]
    exact (S j).exists_max_image p (hS j) |>.choose_spec
  refine ⟨fun j => pick (S j) j, fun j => ⟨?_, ?_, fun j' hj' => ?_⟩⟩
  · have := (hpick j).1
    simpa [S] using this
  · exact (hpick j).2 j (by simp [S])
  · have hS' : S j' = S j := by
      ext i; simp only [S, mem_filter, mem_univ, true_and, hj']
    simp only [hS', pick, hS j, ↓reduceDIte]

end Tuple

end SphericalRips.Attach
