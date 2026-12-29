module

public import TopComb.MixedHelly.Cube

/-! # Lower bounds for mixed products

Averkov and Weismantel, arXiv:1002.0948.
-/

@[expose] public section
noncomputable section
namespace TopComb.MixedHelly

open Finset AbstractConvexity


variable {X E : Type*} [AddCommGroup E] [Module ℝ E] {f : X → E} {d h : ℕ}

private theorem helly_div [Nonempty X] (hh : HellyBound (geom (stack f d)) h) :
    HellyBound (geom f) (h / (2^d)) := by
  classical
  intro F hF ht
  by_cases hf : F.Nonempty
  · let I := F ×ˢ (univ : Finset (Labels d))
    have hI (i : Set X × Labels d) (hi : i ∈ I) : lift i.1 i.2 ∈ (geom (stack f d)).sets :=
      lift_mem (hF _ (mem_product.mp hi).1) _
    have hs (s : Finset (Set X × Labels d)) (hs : s ⊆ I) (he : #s ≤ h) :
        ∃ p, ∀ i ∈ s, p ∈ lift i.1 i.2 := by
      let t (c : Labels d) := s.filter fun i => i.2 = c
      have hsum : #s = ∑ c, #(t c) := card_eq_sum_card_fiberwise (f := Prod.snd)
        (fun _ _ => mem_univ _)
      obtain ⟨c,hc⟩ : ∃ c, #(t c) ≤ h / 2^d := by
        by_contra! hn
        have hc : ∑ _ : Labels d, (h / 2^d + 1) ≤ ∑ c, #(t c) :=
          sum_le_sum fun c _ => hn c
        rw [← hsum,sum_const,smul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_bool,
          Fintype.card_fin,mul_comm] at hc
        have := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^d)).mpr (hc.trans he)
        omega
      obtain ⟨x,hx⟩ := ht ((t c).image Prod.fst)
        (image_subset_iff.mpr fun i hi => (mem_product.mp (hs (mem_filter.mp hi).1)).1)
        (card_image_le.trans hc)
      exact ⟨(x,corner c),fun i hi => ⟨⟨c,rfl⟩,fun e => hx i.1 (mem_image_of_mem _
        (mem_filter.mpr ⟨hi,(corner_inj e).symm⟩))⟩⟩
    obtain ⟨⟨x,z⟩,hx⟩ := helly_use hh hI hs
    obtain ⟨U,hU⟩ := hf
    obtain ⟨a,ha⟩ := (hx (U,fun _ => false) (mem_product.mpr ⟨hU,mem_univ _⟩)).1
    exact ⟨x,fun V hv => (hx (V,a) (mem_product.mpr ⟨hv,mem_univ _⟩)).2 ha.symm⟩
  · simp [not_nonempty_iff_eq_empty.mp hf]

/-- Theorem 1.1, (2). Independent families on the corners of a unit cube. -/
theorem helly_integer_right [Nonempty X] (f : X → E) (d : ℕ) :
    helly f * (2^d : ℕ) ≤ helly (stack f d) := by
  by_cases h : helly (stack f d) = ⊤
  · simp [h]
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp h
  rw [← hk]
  exact (mul_le_mul_left (hellyNumber_le_iff.mpr (helly_div (hellyNumber_le_iff.mp hk.ge)))
    _).trans (by rw [← Nat.cast_mul]; exact Nat.cast_le.mpr (Nat.div_mul_le_self _ _))

private theorem copy_witness (f : X → E) (d : ℕ) {n : ℕ} (hn : (n : ℕ∞) < radon f) :
    (n * 2^d + 1 : ℕ) ≤ radon (stack f d) := by
  classical
  obtain ⟨A,hA,hbad⟩ := (geom f).exists_witness_of_lt_radonNumber one_le_two hn
  let I := A ×ˢ ((univ : Finset (Labels d)).image corner)
  have hi {x : X × Z d} (hx : x ∈ I) : x.1 ∈ A ∧ ∃ a, corner a = x.2 := by
    simpa [I] using hx
  apply (geom (stack f d)).le_radonNumber_of_witness (P := (I : Set (X × Z d)))
  · simp [I,corner_inj.encard_range,hA]
  intro h
  obtain ⟨B,C,hbc,hd,⟨x,z⟩,hb,hc⟩ := ((geom (stack f d)).hasRadonPartition_two_iff _).mp h
  have hB : B ⊆ ↑I := hbc ▸ Set.subset_union_left
  have hC : C ⊆ ↑I := hbc ▸ Set.subset_union_right
  let fiber (S : Set (X × Z d)) (w : Z d) := {y | (y,w) ∈ S}
  have hf {S : Set (X × Z d)} (hs : S ⊆ ↑I)
      (hp : (x,z) ∈ (geom (stack f d)).hull S) (a : Labels d) :
      (x,z) ∈ lift ((geom f).hull (fiber S (corner a))) a := by
    apply (geom (stack f d)).hull_min _ (lift_mem ((geom f).hull_mem _) a) hp
    rintro ⟨y,w⟩ hw
    refine ⟨(hi (hs hw)).2,fun e => (geom f).subset_hull _ ?_⟩
    change w = corner a at e
    subst w
    exact hw
  obtain ⟨a,ha⟩ := (hf hB hb (fun _ => false)).1
  apply hbad
  refine split (B := fiber B (corner a)) (C := fiber C (corner a))
    (fun _ hy => (hi (hB hy)).1) (fun _ hy => (hi (hC hy)).1)
    (Set.disjoint_left.mpr fun _ hy hy' => Set.disjoint_left.mp hd hy hy')
    (mem_hull.mp ((hf hB hb a).2 ha.symm)) (mem_hull.mp ((hf hC hc a).2 ha.symm))

/-- Theorem 1.5, (4). Replicate a Radon-independent set at each corner. -/
theorem radon_integer_right (f : X → E) (d : ℕ) :
    (radon f - 1) * (2^d : ℕ) + 1 ≤ radon (stack f d) := by
  by_cases h : radon (stack f d) = ⊤
  · simp [h]
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp h
  have hr : radon f ≤ k := by
    by_contra! hn
    have h' := Nat.cast_le (α := ℕ∞) |>.mp ((copy_witness f d hn).trans hk.ge)
    have := Nat.le_mul_of_pos_right k (by positivity : 0 < 2^d)
    omega
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hr)
  have hp := hellyNumber_add_one_le (geom f)
  change helly f + 1 ≤ radon f at hp
  have h1 : 1 ≤ n := by
    exact_mod_cast (show (1 : ℕ∞) ≤ n from le_trans (by simp) (hp.trans hn.ge))
  rw [← hn,← Nat.cast_one (R := ℕ∞),← ENat.natCast_sub,← Nat.cast_mul,← Nat.cast_add]
  apply copy_witness
  rw [← hn,Nat.cast_lt]
  omega

end TopComb.MixedHelly
