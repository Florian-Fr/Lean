module

public import TopComb.Por.DominantConverse
public import TopComb.Por.GenericLinear
public import TopComb.Por.Universal

@[expose] public section

/-!
# Pór's universality of Tverberg partitions for points in general position

Pór's Theorem 1.7 (arXiv:1805.07197) for points in general position, for all numbers of parts at
once (`exists_subseq_isColorfulTuple_iff`): every long enough sequence of points of `ℝ^d`, any at
most `d + 1` of which are affinely independent, has a subsequence of length `m` whose minimal
Tverberg tuples (`IsTverbergTuple`, minimal under inclusion) are exactly the colorful tuples
(`IsColorfulTuple`).

The proof follows Pór:
* a generic affine map puts the lifts `(1, x i)` in general position (`exists_affine_GP`); affine
  isomorphisms preserve Tverberg tuples (`isTverbergTuple_affine_iff`);
* universality (`universal`, Pór's Theorem 1.3) gives a subsequence that is ordered
  `q`-increasing after an injective linear map `T` fixing the coordinates beyond `d`;
* Ramsey's theorem gives a dominant subsequence (`exists_dom_subseq`), and every `(d + 1)`-th
  point of it is super-dominant;
* on a super-dominant sequence the minimal Tverberg tuples are the colorful ones
  (`isColorfulTuple_iff_minimal_superDom`), for `2 ≤ r ≤ m`; for `r = 1` both are the singletons
  (`isColorfulTuple_one_iff`), and for `r > m` neither exists.
-/

noncomputable section

open Finset Function
open scoped Matrix

namespace TopComb

namespace TverbergUniversal

open SuperDomTverberg GenericLinear Por

variable {d : ℕ}

/-- **Affine invariance.** An injective affine map `y ↦ A y + b` preserves Tverberg tuples. -/
theorem isTverbergTuple_affine_iff {N r : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (b : Fin d → ℝ) (y : Fin N → Fin d → ℝ) (S : Fin r → Finset (Fin N)) :
    IsTverbergTuple (fun i => A *ᵥ y i + b) S ↔ IsTverbergTuple y S := by
  set f : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
    ⟨fun z => A *ᵥ z + b, Matrix.mulVecLin A, fun p v => by
      simp only [vadd_eq_add, Matrix.mulVecLin_apply, Matrix.mulVec_add]
      abel⟩ with hf
  have hfinj : Injective f := fun z z' h => by
    have h' : A *ᵥ z + b = A *ᵥ z' + b := h
    exact Matrix.mulVec_injective_of_det_ne_zero hA (add_right_cancel h')
  have himg : ∀ j, convexHull ℝ ((fun i => A *ᵥ y i + b) '' ↑(S j)) =
      f '' convexHull ℝ (y '' ↑(S j)) := fun j => by
    rw [AffineMap.image_convexHull, ← Set.image_comp]
    rfl
  simp only [IsTverbergTuple, himg]
  refine and_congr_right fun _ => ⟨fun ⟨z, hz⟩ => ?_, fun ⟨p, hp⟩ => ?_⟩
  · rw [Set.mem_iInter] at hz
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact ⟨0, Set.mem_iInter.2 fun j => j.elim0⟩
    · obtain ⟨p, hp, rfl⟩ := hz ⟨0, hr⟩
      refine ⟨p, Set.mem_iInter.2 fun j => ?_⟩
      obtain ⟨p', hp', hpp⟩ := hz j
      rwa [← hfinj hpp]
  · rw [Set.mem_iInter] at hp
    exact ⟨f p, Set.mem_iInter.2 fun j => ⟨p, hp j, rfl⟩⟩

/-- **One part**: the colorful `1`-tuples and the minimal Tverberg `1`-tuples are the
singletons. -/
theorem isColorfulTuple_one_iff {N : ℕ} (y : Fin N → Fin d → ℝ) (S : Fin 1 → Finset (Fin N)) :
    IsColorfulTuple 1 d S ↔ IsTverbergTuple y S ∧
      ∀ S' : Fin 1 → Finset (Fin N), (∀ j, S' j ⊆ S j) → S' ≠ S → ¬ IsTverbergTuple y S' := by
  have hT : ∀ S' : Fin 1 → Finset (Fin N), IsTverbergTuple y S' ↔ (S' 0).Nonempty := by
    intro S'
    simp only [IsTverbergTuple]
    constructor
    · rintro ⟨-, z, hz⟩
      rw [Set.mem_iInter] at hz
      have := hz 0
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      simp [h] at this
    · rintro ⟨i, hi⟩
      refine ⟨fun a b hab => absurd (Subsingleton.elim a b) hab, y i,
        Set.mem_iInter.2 fun j => ?_⟩
      rw [Subsingleton.elim j 0]
      exact subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  have hext : ∀ S' : Fin 1 → Finset (Fin N), S' = S ↔ S' 0 = S 0 := fun S' =>
    ⟨fun h => by rw [h], fun h => funext fun j => by rw [Subsingleton.elim j 0, h]⟩
  have hsub : ∀ a b : Fin ((1 - 1) * (d + 1) + 1), a = b := fun a b =>
    Fin.ext (by have := a.2; have := b.2; simp only [Nat.sub_self, zero_mul, zero_add] at *; omega)
  simp only [hT]
  constructor
  · rintro ⟨e, c, -, hSj⟩
    have h0 : S 0 = {e 0} := by
      rw [hSj 0]
      ext i
      rw [mem_singleton, mem_map]
      constructor
      · rintro ⟨k, -, rfl⟩
        rw [hsub k 0]
        rfl
      · rintro rfl
        exact ⟨0, mem_filter.2 ⟨mem_univ _, Subsingleton.elim _ _⟩, rfl⟩
    refine ⟨⟨e 0, by rw [h0]; exact mem_singleton_self _⟩,
      fun S' hS' hne hS'n => hne ((hext S').2 ?_)⟩
    have := hS' 0
    rw [h0] at this ⊢
    exact (subset_singleton_iff.1 this).resolve_left hS'n.ne_empty
  · rintro ⟨⟨i, hi⟩, hmin⟩
    have h0 : S 0 = {i} := by
      by_contra hne
      refine hmin (fun _ => {i}) (fun j => ?_) (fun h => hne ?_) ⟨i, mem_singleton_self _⟩
      · rw [Subsingleton.elim j 0]
        exact singleton_subset_iff.2 hi
      · exact ((hext _).1 h).symm
    refine ⟨OrderEmbedding.ofStrictMono (fun _ => i) fun a b h => absurd h (by
      rw [hsub a b]; exact lt_irrefl _), fun _ => 0,
      fun k => ⟨fun a b _ => Subsingleton.elim a b, fun j => ⟨0, Subsingleton.elim _ _⟩⟩,
      fun j => ?_⟩
    rw [Subsingleton.elim j 0, h0]
    ext i'
    rw [mem_singleton, mem_map]
    constructor
    · rintro rfl
      exact ⟨0, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩
    · rintro ⟨_, -, h⟩
      exact h.symm

/-- **More parts than points**: neither colorful tuples nor Tverberg tuples exist. -/
theorem not_isColorfulTuple_of_lt {N r : ℕ} (hr : N < r) (S : Fin r → Finset (Fin N)) :
    ¬ IsColorfulTuple r d S := by
  rintro ⟨e, -, -, -⟩
  have := Fintype.card_le_of_embedding e.toEmbedding
  simp only [Fintype.card_fin] at this
  have : r ≤ (r - 1) * (d + 1) + 1 := by
    have := Nat.le_mul_of_pos_right (r - 1) (show 0 < d + 1 by omega)
    omega
  omega

theorem not_isTverbergTuple_of_lt {N r : ℕ} (hr : N < r) (y : Fin N → Fin d → ℝ)
    (S : Fin r → Finset (Fin N)) : ¬ IsTverbergTuple y S := by
  rintro ⟨hdisj, z, hz⟩
  rw [Set.mem_iInter] at hz
  have hne : ∀ j, (S j).Nonempty := fun j => by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := hz j
    simp [h] at this
  have h1 : ∑ j, #(S j) ≤ N := by
    rw [← card_biUnion fun i _ j _ hij => hdisj i j hij]
    exact (card_le_univ _).trans (by simp)
  have h2 : r ≤ ∑ j, #(S j) := by
    have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin r))) =>
      Nat.one_le_iff_ne_zero.2 (hne j).card_pos.ne'
    simpa using this
  omega

end TverbergUniversal

open TverbergUniversal SuperDomTverberg GenericLinear Por in
/-- **Pór's Theorem 1.7 for points in general position** (arXiv:1805.07197), for all numbers `r`
of parts at once: every long enough sequence of points of `ℝ^d`, any at most `d + 1` of which
are affinely independent, has a subsequence of length `m` whose minimal Tverberg `r`-tuples are
exactly the colorful `r`-tuples, for every `r ≥ 1`. -/
theorem exists_subseq_isColorfulTuple_iff (d m : ℕ) : ∃ N, ∀ x : Fin N → Fin d → ℝ,
    (∀ k ≤ d + 1, ∀ s : Fin k ↪ Fin N, AffineIndependent ℝ (x ∘ s)) →
    ∃ e : Fin m ↪o Fin N, ∀ r, 1 ≤ r → ∀ S : Fin r → Finset (Fin m),
      IsColorfulTuple r d S ↔ IsTverbergTuple (x ∘ e) S ∧
        ∀ S' : Fin r → Finset (Fin m), (∀ j, S' j ⊆ S j) → S' ≠ S →
          ¬ IsTverbergTuple (x ∘ e) S' := by
  set q : ℝ := ((m * (d + 1)).factorial : ℝ) + 100 with hqdef
  have hf : (1 : ℝ) ≤ ((m * (d + 1)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hq1 : 1 < q := by linarith
  have hq100 : 100 ≤ q := by linarith
  set L₀ := m + (m * (d + 1) + 1) with hL₀
  set Lb := (d + 1) * L₀ + 6 with hLb
  obtain ⟨N₂, hN₂⟩ := exists_dom_subseq q hq1 (d + 1) Lb
  obtain ⟨N, hN⟩ := universal (D := d + 1) (by omega) hq100 N₂
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨A, b, hA, hGP⟩ := exists_affine_GP x hx
  set x' : Fin N → Fin d → ℝ := fun i => A *ᵥ x i + b with hx'
  obtain ⟨e₁, T, hTinj, hTid, hord⟩ := hN (lift x') (fun i => by rw [lift_zero]; exact one_pos)
    (fun p _ hp => hGP p hp)
  obtain ⟨e₂, hdom⟩ := hN₂ _ hord
  have hιlt : ∀ i : Fin L₀, (d + 1) * (i : ℕ) < Lb := fun i => by
    have := Nat.mul_lt_mul_of_pos_left i.2 (show 0 < d + 1 by omega)
    omega
  set ι : Fin L₀ ↪o Fin Lb := OrderEmbedding.ofStrictMono (fun i => ⟨(d + 1) * i, hιlt i⟩)
    fun a b h => Fin.mk_lt_mk.2 (Nat.mul_lt_mul_of_pos_left h (by omega)) with hι
  set E : Fin L₀ ↪o Fin N := ι.trans (e₂.trans e₁) with hE
  set xL : Fin L₀ → Fin d → ℝ := fun i => x' (E i) with hxL
  have hu : SuperDom q (d + 1) fun i => T (lift xL i) := by
    refine ⟨Lb, (fun i => T (lift x' (e₁ i))) ∘ e₂, ι, by omega, ⟨fun i => hord.1 (e₂ i),
      fun i j hij => hord.2 (e₂ i) (e₂ j) (e₂.strictMono hij)⟩, hdom, fun i j hij => ?_,
      fun i => rfl⟩
    have h1 : (i : ℕ) + 1 ≤ j := hij
    have h2 := Nat.mul_le_mul_left (d + 1) h1
    simp only [hι]
    rw [Nat.mul_add, mul_one] at h2
    exact h2
  have hmL : m ≤ L₀ := by omega
  refine ⟨(Fin.castLEOrderEmb hmL).trans E, fun r hr S => ?_⟩
  have hinv : ∀ S' : Fin r → Finset (Fin m),
      IsTverbergTuple (x ∘ ((Fin.castLEOrderEmb hmL).trans E)) S' ↔
        IsTverbergTuple (fun i => xL (Fin.castLE hmL i)) S' := fun S' =>
    (isTverbergTuple_affine_iff hA b (fun i => x (E (Fin.castLE hmL i))) S').symm
  simp only [hinv]
  rcases Nat.lt_or_ge m r with hmr | hrm
  · exact ⟨fun h => absurd h (not_isColorfulTuple_of_lt hmr S),
      fun h => absurd h.1 (not_isTverbergTuple_of_lt hmr _ S)⟩
  rcases Nat.lt_or_ge r 2 with hr1 | hr2
  · obtain rfl : r = 1 := by omega
    exact isColorfulTuple_one_iff _ S
  · have hqr : ((r * (d + 1)).factorial : ℝ) < q := by
      have h1 : (r * (d + 1)).factorial ≤ (m * (d + 1)).factorial :=
        Nat.factorial_le (Nat.mul_le_mul_right _ hrm)
      have h2 : ((r * (d + 1)).factorial : ℝ) ≤ ((m * (d + 1)).factorial : ℝ) := by
        exact_mod_cast h1
      linarith
    have hroom : m + ((r - 1) * (d + 1) + 1) ≤ L₀ := by
      have := Nat.mul_le_mul_right (d + 1) (show r - 1 ≤ m by omega)
      omega
    exact isColorfulTuple_iff_minimal_superDom hr2 hqr T hTinj hTid hu hroom S

end TopComb
