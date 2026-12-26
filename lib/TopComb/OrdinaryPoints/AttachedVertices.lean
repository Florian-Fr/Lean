module

public import TopComb.OrdinaryPoints.Search
public import Mathlib.Data.Fintype.Prod

/-!
# Attached ordinary vertices

Let `𝒱` be a sign system, i.e. an arrangement of pseudolines, and let `g` be a line.

* `OrdinaryPoints.IsOrdinary 𝒱 X`: the vertex `X` is on exactly two lines.
* `OrdinaryPoints.IsAttached 𝒱 g X`: the ordinary vertex `X` is attached to the line `g`, i.e. `X`
  is not on `g`, and on each of the two lines through `X` the next vertex in some direction is on
  `g`. Then the two lines and `g` bound a triangular region.
* `OrdinaryPoints.IsSingle 𝒱 g s`: the common vertex of `s` and `g` is ordinary.
* `IsSignSystem.exists_three_attached`: if no vertex on `g` is ordinary, then at least three
  vertices are attached to `g` (up to the sign).
* `IsSignSystem.exists_two_attached`: if exactly one vertex on `g` is ordinary, then at least two
  vertices are attached to `g`.

Both statements are due to L. M. Kelly and W. O. J. Moser for lines in the projective plane.
-/

@[expose] public section

namespace TopComb.OrdinaryPoints

variable {E : Type*} {𝒱 : Set (E → SignType)}

/-- A vertex on exactly two lines. -/
def IsOrdinary (𝒱 : Set (E → SignType)) (X : E → SignType) : Prop :=
  X ∈ 𝒱 ∧ ∃ i j, i ≠ j ∧ ∀ e, X e = 0 ↔ e = i ∨ e = j

/-- An ordinary vertex `X` is attached to the line `g` if `X` is not on `g`, and on each line
through `X` there is a vertex `Z` on `g` such that no line separates `X` and `Z`. -/
def IsAttached (𝒱 : Set (E → SignType)) (g : E) (X : E → SignType) : Prop :=
  IsOrdinary 𝒱 X ∧ X g ≠ 0 ∧ ∀ i, X i = 0 → ∃ Z ∈ 𝒱, Z i = 0 ∧ Z g = 0 ∧ Conf X Z

/-- The common vertices of `s` and `g` are on no other lines. -/
def IsSingle (𝒱 : Set (E → SignType)) (g s : E) : Prop :=
  s ≠ g ∧ ∀ X ∈ 𝒱, X g = 0 → X s = 0 → ∀ e, X e = 0 → e = g ∨ e = s

namespace IsSignSystem

variable {e P R N : E → SignType} {g a c i j m : E} {σ : SignType}

theorem isSingle_of_middle (h : IsSignSystem 𝒱) (he : e ∈ 𝒱) (hP : P ∈ 𝒱) (hR : R ∈ 𝒱)
    (h1 : e g = 1) (h2 : P g = 0) (h3 : R g = 0) (hPe : Conf e P) (hRe : Conf e R) (h5 : e m = 0)
    (h6 : P m ≠ 0) (h7 : R m = -P m) (h8 : R ≠ -P) : IsSingle 𝒱 g m := by
  refine ⟨?_, fun M hM h9 h10 m' h11 =>
    (h.not_parallel_of_middle he hP hR hM one_ne_zero h1 h2 h3 h9
    hPe hRe h5 h6 h7 h8 h10 h11).symm⟩
  rintro rfl
  rw [h1] at h5
  exact one_ne_zero h5

/-- Two vertices with a common line in the affine part are equal if they have a second one. -/
theorem eq_of_affine (h : IsSignSystem 𝒱) {X Y : E → SignType} (hX : X ∈ 𝒱) (hY : Y ∈ 𝒱)
    (hij : i ≠ j) (h1 : X g = 1) (h2 : Y g = 1) (h3 : X i = 0) (h4 : X j = 0) (h5 : Y i = 0)
    (h6 : Y j = 0) : Y = X :=
  h.eq_of_sign (g := g) hX hY hij h3 h4 h5 h6 (by rw [h1]; exact one_ne_zero) (by rw [h1, h2])

/-- A vertex of the affine part and a vertex at infinity have at most one common line. -/
theorem not_two_of_infinity (h : IsSignSystem 𝒱) (he : e ∈ 𝒱) (hN : N ∈ 𝒱) (h1 : e g = 1)
    (h2 : N g = 0) (hij : i ≠ j) (h3 : e i = 0) (h4 : e j = 0) (h5 : N i = 0) : N j ≠ 0 :=
  fun h6 => by
    rcases h.eq_or_eq_neg he hN hij h3 h4 h5 h6 with h7 | h7 <;> rw [h7] at h2
    · rw [h1] at h2
      exact one_ne_zero h2
    · rw [Pi.neg_apply, h1] at h2
      exact absurd h2 (by decide)

/-- If a vertex is not separated from the two ends of a line `c`, then all lines are single that are
not parallel to `c`. -/
theorem isSingle_of_conf_neg (h : IsSignSystem 𝒱) (he : e ∈ 𝒱) (hN : N ∈ 𝒱) (h1 : e g = 1)
    (h2 : N g = 0) (h3 : Conf e N) (h4 : Conf e (-N)) (hm : N m ≠ 0) : IsSingle 𝒱 g m := by
  have h5 : ∀ i, N i ≠ 0 → e i = 0 := fun i hi => by
    have h6 := h3 i
    have h7 := h4 i
    rw [Pi.neg_apply] at h7
    signs
  refine ⟨fun h6 => hm (h6 ▸ h2), fun M hM h6 h7 m' h8 => ?_⟩
  by_contra! hne
  have h9 : N m' ≠ 0 := fun h9 => by
    rcases h.eq_or_eq_neg hN hM hne.1 h9 h2 h8 h6 with rfl | rfl
    · exact hm h7
    · rw [Pi.neg_apply] at h7
      signs
  exact h.not_two_of_infinity he hM h1 h6 hne.2 (h5 _ h9) (h5 _ hm) h8 h7

end IsSignSystem

namespace Rays

variable {g a : E} {σ : SignType} {N e : E → SignType} {Z w : E → E → SignType} {i j m : E}

theorem before_signs (h : Rays 𝒱 g a σ N Z w) (h1 : Before N Z w i j) (he : e ∈ 𝒱) (heg : e g = 1)
    (hi : e i = 0) (hj : e j = 0) : Z i j = -N j ∧ Z j i = N i := by
  have h2 := h1.endSign_symm h
  obtain ⟨hi', hj', hij, h3⟩ := h1
  have h4 := h.ne_zero_of_mem hj' hij he heg hi hj
  have h5 := h.ne_zero_of_mem hi' hij.symm he heg hj hi
  simp only [endSign, h4, h5, ite_false] at h2 h3
  exact ⟨h2, h3⟩

theorem isSingle_of_before (h : Rays 𝒱 g a σ N Z w) (he : e ∈ 𝒱) (heg : e g = 1) (hi : e i = 0)
    (hj : e j = 0) (hm : e m = 0) (h1 : Before N Z w i m) (h2 : Before N Z w m j)
    (hi' : Conf e (Z i)) (hj' : Conf e (Z j)) :
    IsSingle 𝒱 g m ∧ Z i m ≠ 0 ∧ Z j m = -Z i m := by
  have h3 := (h.before_signs h1 he heg hi hm).1
  have h4 := (h.before_signs h2 he heg hm hj).2
  have h5 := h1.2.1
  have h6 : Z i m ≠ 0 := by signs
  have h7 : Z j m = -Z i m := by signs
  refine ⟨h.sys.isSingle_of_middle he (h.Z_mem h1.1) (h.Z_mem h2.2.1) heg (h.Z_g h1.1)
    (h.Z_g h2.2.1)
    hi' hj' hm h6 h7 fun h8 => ?_, h6, h7⟩
  have h9 := congrFun h8 a
  have h10 := h.σ_ne
  rw [Pi.neg_apply, h.Z_a h1.1, h.Z_a h2.2.1] at h9
  signs

/-- **Three lines through a vertex without further vertices towards their ends**: one of the lines
is in the middle; it is single. -/
theorem exists_middle (h : Rays 𝒱 g a σ N Z w) (he : e ∈ 𝒱) (heg : e g = 1)
    (hfree : ∀ i, e i = 0 → N i ≠ 0 ∧ Conf e (Z i)) (hi : e i = 0) (hj : e j = 0) (hm : e m = 0)
    (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    (IsSingle 𝒱 g i ∧ Z j i ≠ 0 ∧ Z m i = -Z j i) ∨ (IsSingle 𝒱 g j ∧ Z i j ≠ 0 ∧ Z m j = -Z i j) ∨
      (IsSingle 𝒱 g m ∧ Z i m ≠ 0 ∧ Z j m = -Z i m) := by
  have key : ∀ i j m, e i = 0 → e j = 0 → e m = 0 → Before N Z w i m → Before N Z w m j →
      IsSingle 𝒱 g m ∧ Z i m ≠ 0 ∧ Z j m = -Z i m := fun i j m hi hj hm h1 h2 =>
    h.isSingle_of_before he heg hi hj hm h1 h2 (hfree i hi).2 (hfree j hj).2
  have hswap : ∀ {p : Prop} {x y : SignType}, p ∧ x ≠ 0 ∧ y = -x → p ∧ y ≠ 0 ∧ x = -y := by
    rintro p x y ⟨h1, h2, h3⟩
    exact ⟨h1, by signs, by signs⟩
  have h1 := (hfree i hi).1
  have h2 := (hfree j hj).1
  have h3 := (hfree m hm).1
  rcases h.before_or h1 h2 hij with h4 | h4 <;> rcases h.before_or h1 h3 him with h5 | h5 <;>
    rcases h.before_or h2 h3 hjm with h6 | h6
  · exact Or.inr (Or.inl (key i m j hi hm hj h4 h6))
  · exact Or.inr (Or.inr (key i j m hi hj hm h5 h6))
  · exact (h.not_before_symm (h.before_trans h4 h6) h5).elim
  · exact Or.inl (hswap (key m j i hm hj hi h5 h4))
  · exact Or.inl (key j m i hj hm hi h4 h5)
  · exact (h.not_before_symm (h.before_trans h6 h4) h5).elim
  · exact Or.inr (Or.inr (hswap (key j i m hj hi hm h6 h5)))
  · exact Or.inr (Or.inl (hswap (key m i j hm hi hj h6 h4)))

/-- A vertex without further vertices towards the ends of its lines is attached, or one of its lines
is single. -/
theorem isAttached_or (h : Rays 𝒱 g a σ N Z w) (he : e ∈ 𝒱) (heg : e g = 1)
    (hfree : ∀ i, e i = 0 → N i ≠ 0 ∧ Conf e (Z i)) :
    IsAttached 𝒱 g e ∨ ∃ m, e m = 0 ∧ IsSingle 𝒱 g m := by
  obtain ⟨i, -, hi⟩ := h.sys.exists_ne he g
  obtain ⟨j, hij, hj⟩ := h.sys.exists_ne he i
  by_cases h1 : ∃ m, e m = 0 ∧ m ≠ i ∧ m ≠ j
  · obtain ⟨m, hm, hmi, hmj⟩ := h1
    rcases h.exists_middle he heg hfree hi hj hm hij.symm hmi.symm hmj.symm with h2 | h2 | h2
    exacts [Or.inr ⟨i, hi, h2.1⟩, Or.inr ⟨j, hj, h2.1⟩, Or.inr ⟨m, hm, h2.1⟩]
  · push Not at h1
    refine Or.inl ⟨⟨he, i, j, hij.symm, fun e' => ⟨fun h2 => ?_, ?_⟩⟩,
      by rw [heg]; exact one_ne_zero,
      fun e' he' => ⟨Z e', h.Z_mem (hfree e' he').1, h.Z_self (hfree e' he').1,
        h.Z_g (hfree e' he').1, (hfree e' he').2⟩⟩
    · by_cases h3 : e' = i
      · exact Or.inl h3
      · exact Or.inr (h1 e' h2 h3)
    · rintro (rfl | rfl) <;> assumption

end Rays

namespace IsSignSystem

variable [Finite E] {e P R N : E → SignType} {g a c i j m s : E} {σ : SignType}

/-- **Nothing beyond the line `c`.** If the side `σ` of `c` contains no vertex, then the last vertex
of `c` in any direction is also the last vertex of the other lines through it, and of two such lines
one is single. -/
theorem exists_end_of_empty (h : IsSignSystem 𝒱) (hcg : c ≠ g) (hσ : σ ≠ 0)
    (hempty : ∀ v ∈ 𝒱, v g = 1 → v c ≠ σ) (hN : N ∈ 𝒱) (hNg : N g = 0) (hNc : N c = 0) :
    ∃ e ∈ 𝒱, e g = 1 ∧ e c = 0 ∧ Conf e N ∧
      (∀ i, i ≠ c → e i = 0 → ∃ Z ∈ 𝒱, Z i = 0 ∧ Z g = 0 ∧ Conf e Z) ∧
      ∀ i j, i ≠ c → j ≠ c → i ≠ j → e i = 0 → e j = 0 → IsSingle 𝒱 g i ∨ IsSingle 𝒱 g j := by
  obtain ⟨Z, w, hr⟩ := h.exists_rays hcg hσ hN hNg hNc
  obtain ⟨m, hm⟩ := h.exists_ne_zero hN
  obtain ⟨X, hX, -, h1, h2⟩ := hr.exists_meet_a hm
  obtain ⟨e, he, h3, h4, h5, -⟩ := h.exists_last one_ne_zero hN hNc hNg X hX h1 h2
  have h6 : ∀ i, i ≠ c → e i = 0 → N i ≠ 0 ∧ Conf e (Z i) := fun i hi hei => by
    have h7 := h.not_two_of_infinity he hN h4 hNg hi.symm h3 hei hNc
    have h8 := hr.segment h7 he h4 hei c
    have h9 := hempty _ (hr.w_mem h7) (hr.w_g h7)
    have h10 := hr.Z_a h7
    have h11 : w i = e := h.eq_of_affine he (hr.w_mem h7) hi h4 (hr.w_g h7) hei h3 (hr.w_self h7)
      (by signs)
    exact ⟨h7, h11 ▸ hr.conf h7⟩
  refine ⟨e, he, h4, h3, h5, fun i hi hei => ⟨Z i, hr.Z_mem (h6 i hi hei).1,
    hr.Z_self (h6 i hi hei).1, hr.Z_g (h6 i hi hei).1, (h6 i hi hei).2⟩,
    fun i j hi hj hij hei hej =>
    ?_⟩
  have key : ∀ i j, i ≠ c → j ≠ c → e i = 0 → e j = 0 → Rays.Before N Z w i j →
      IsSingle 𝒱 g j := fun i j hi hj hei hej h7 => by
    have h8 := (hr.before_signs h7 he h4 hei hej).1
    have h9 := (h6 j hj hej).1
    refine h.isSingle_of_middle he (hr.Z_mem h7.1) hN h4 (hr.Z_g h7.1) hNg (h6 i hi hei).2 h5 hej
      (by signs) (by signs) fun h10 => ?_
    have h11 := congrFun h10 c
    rw [Pi.neg_apply, hNc, hr.Z_a h7.1] at h11
    signs
  rcases hr.before_or (h6 i hi hei).1 (h6 j hj hej).1 hij with h7 | h7
  · exact Or.inr (key i j hi hj hei hej h7)
  · exact Or.inl (key j i hj hi hej hei h7)

/-- If the side `σ` of `c` contains no vertex, and only `c` can be single, then the two last
vertices of `c` are attached. -/
theorem exists_two_attached_of_empty (h : IsSignSystem 𝒱) (hcg : c ≠ g) (hσ : σ ≠ 0)
    (hempty : ∀ v ∈ 𝒱, v g = 1 → v c ≠ σ) (hs : ∀ i, IsSingle 𝒱 g i → i = c) :
    ∃ e₁ e₂, IsAttached 𝒱 g e₁ ∧ IsAttached 𝒱 g e₂ ∧ e₁ g = 1 ∧ e₂ g = 1 ∧ e₁ c = 0 ∧ e₂ c = 0 ∧
      e₁ ≠ e₂ := by
  have key : ∀ N ∈ 𝒱, N g = 0 → N c = 0 → ∃ e, IsAttached 𝒱 g e ∧ e g = 1 ∧ e c = 0 ∧ Conf e N := by
    intro N hN hNg hNc
    obtain ⟨e, he, h1, h2, h3, h4, h5⟩ := h.exists_end_of_empty hcg hσ hempty hN hNg hNc
    obtain ⟨i, hi, hei⟩ := h.exists_ne he c
    refine ⟨e, ⟨⟨he, c, i, hi.symm, fun e' => ⟨fun h6 => ?_, ?_⟩⟩, by rw [h1]; exact one_ne_zero,
      fun j hj => ?_⟩, h1, h2, h3⟩
    · by_contra! hne
      rcases h5 i e' hi hne.1 hne.2.symm hei h6 with h7 | h7
      · exact hi (hs _ h7)
      · exact hne.1 (hs _ h7)
    · rintro (rfl | rfl) <;> assumption
    · by_cases hjc : j = c
      · exact ⟨N, hN, hjc ▸ hNc, hNg, h3⟩
      · exact h4 j hjc hj
  obtain ⟨N, hN, hNg, hNc⟩ := h.exists_meet hcg.symm
  obtain ⟨e₁, h1, h2, h3, h4⟩ := key N hN hNg hNc
  obtain ⟨e₂, h5, h6, h7, h8⟩ := key (-N) (h.neg_mem hN) (by simp [hNg]) (by simp [hNc])
  refine ⟨e₁, e₂, h1, h5, h2, h6, h3, h7, ?_⟩
  rintro rfl
  obtain ⟨m, hm⟩ := h.exists_ne_zero hN
  have h9 := hs m (h.isSingle_of_conf_neg h1.1.1 hN h2 hNg h4 h8 hm)
  exact hm (h9 ▸ hNc)

/-- **A line with exactly one ordinary vertex** has at least two attached vertices. -/
theorem exists_two_attached (h : IsSignSystem 𝒱) (hsg : IsSingle 𝒱 g s)
    (hs : ∀ i, IsSingle 𝒱 g i → i = s) :
    ∃ e₁ e₂, IsAttached 𝒱 g e₁ ∧ IsAttached 𝒱 g e₂ ∧ e₁ g = 1 ∧ e₂ g = 1 ∧ e₁ ≠ e₂ := by
  by_cases hempty : ∃ σ, σ ≠ 0 ∧ ∀ v ∈ 𝒱, v g = 1 → v s ≠ σ
  · obtain ⟨σ, hσ, h1⟩ := hempty
    obtain ⟨e₁, e₂, h2, h3, h4, h5, -, -, h6⟩ := h.exists_two_attached_of_empty hsg.1 hσ h1 hs
    exact ⟨e₁, e₂, h2, h3, h4, h5, h6⟩
  push Not at hempty
  have key : ∀ σ ≠ 0, ∃ e, IsAttached 𝒱 g e ∧ e g = 1 ∧ e s = σ := by
    intro σ hσ
    obtain ⟨v, hv, h1, h2⟩ := hempty σ hσ
    obtain ⟨N, hN, hNg, hNs⟩ := h.exists_meet hsg.1.symm
    obtain ⟨Z, w, hr⟩ := h.exists_rays hsg.1 hσ hN hNg hNs
    obtain ⟨i₀, hi₀⟩ := hr.exists_isStart hv h1 h2
    obtain ⟨i, hi, -, hi'⟩ := hr.exists_free hi₀
    have h3 := hr.w_g hi.1
    refine ⟨w i, (hr.isAttached_or (hr.w_mem hi.1) h3 fun j hj => ?_).resolve_right ?_, h3, hi.2.1⟩
    · have h4 : N j ≠ 0 := fun h4 => by
        rcases hsg.2 N hN hNg hNs j h4 with rfl | rfl
        · rw [h3] at hj
          exact one_ne_zero hj
        · exact hσ (hi.2.1.symm.trans hj)
      exact ⟨h4, hi' j h4 hj ▸ hr.conf h4⟩
    · rintro ⟨m, hm, hm'⟩
      rw [hs m hm', hi.2.1] at hm
      exact hσ hm
  obtain ⟨e₁, h1, h2, h3⟩ := key 1 (by decide)
  obtain ⟨e₂, h4, h5, h6⟩ := key (-1) (by decide)
  refine ⟨e₁, e₂, h1, h4, h2, h5, ?_⟩
  rintro rfl
  exact absurd (h3.symm.trans h6) (by decide)

/-- If no line is single, then every side of a line `a` that contains a vertex contains an attached
vertex. -/
theorem exists_attached_on_side (h : IsSignSystem 𝒱) (hs : ∀ i, ¬IsSingle 𝒱 g i) :
    ∀ a σ, a ≠ g → σ ≠ 0 → (∃ v ∈ 𝒱, v g = 1 ∧ v a = σ) →
      ∃ e, IsAttached 𝒱 g e ∧ e g = 1 ∧ e a = σ := by
  suffices ∀ n, ∀ a σ, a ≠ g → σ ≠ 0 → {v | v ∈ 𝒱 ∧ v g = 1 ∧ v a = σ}.ncard = n →
      (∃ v ∈ 𝒱, v g = 1 ∧ v a = σ) → ∃ e, IsAttached 𝒱 g e ∧ e g = 1 ∧ e a = σ from
    fun a σ h1 h2 => this _ a σ h1 h2 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro a σ hag hσ rfl ⟨v, hv, hvg, hva⟩
    obtain ⟨N, hN, hNg, hNa⟩ := h.exists_meet hag.symm
    obtain ⟨Z, w, hr⟩ := h.exists_rays hag hσ hN hNg hNa
    obtain ⟨i₀, hi₀⟩ := hr.exists_isStart hv hvg hva
    obtain ⟨i, hi, -, hi'⟩ := hr.exists_free hi₀
    have h3 := hr.w_g hi.1
    have hwa := hi.2.1
    by_cases hc : ∃ c, w i c = 0 ∧ N c = 0
    swap
    · push Not at hc
      exact ⟨w i, (hr.isAttached_or (hr.w_mem hi.1) h3 fun j hj =>
        ⟨hc j hj, hi' j (hc j hj) hj ▸ hr.conf (hc j hj)⟩).resolve_right
          fun ⟨m, _, hm⟩ => hs m hm, h3, hwa⟩
    obtain ⟨c, hc, hNc⟩ := hc
    have hcg : c ≠ g := by
      rintro rfl
      rw [h3] at hc
      exact one_ne_zero hc
    -- the line `c` is parallel to `a`; the side of `c` that does not contain `a`
    obtain ⟨X, hX, h4, h5, h6⟩ := hr.exists_meet_a hi.1
    have hic : i ≠ c := fun h7 => hi.1 (h7 ▸ hNc)
    have hXc : X c ≠ 0 := fun h7 => by
      have h8 := h.eq_of_affine hX (hr.w_mem hi.1) hic h6 h3 h4 h7 (hr.w_self hi.1) hc
      rw [h8, h5] at hwa
      exact hσ hwa.symm
    have hσ' : -X c ≠ 0 := by signs
    have hsub : ∀ v ∈ 𝒱, v g = 1 → v c = -X c → v a = σ := by
      intro v hv hvg hvc
      by_contra hva
      have h7 : v a ≠ 0 := fun h7 => by
        have := h.eq_of_parallel (g := g) hX hv hN h5 h7 hNa one_ne_zero h6 hvg hNg hNc
        signs
      obtain ⟨j, hj, hvj⟩ : ∃ j, N j ≠ 0 ∧ v j = 0 := by
        obtain ⟨j, -, hj⟩ := h.exists_ne hv g
        obtain ⟨m, hm, hm'⟩ := h.exists_ne hv j
        by_cases h8 : N j = 0
        · exact ⟨m, h.not_two_of_infinity hv hN hvg hNg hm.symm hj hm' h8, hm'⟩
        · exact ⟨j, h8, hj⟩
      obtain ⟨L, hL, h8, h9, h10⟩ := hr.exists_meet_a hj
      have hjc : j ≠ c := fun h11 => hj (h11 ▸ hNc)
      obtain ⟨K, hK, h11, h12, h13⟩ := h.exists_meet_sign (𝒱 := 𝒱) (g := g) hjc one_ne_zero
        fun Y hY h11 h12 h13 => by
          rcases h.eq_or_eq_neg hY hN hcg h12 h13 hNc hNg with rfl | rfl
          · exact hj h11
          · exact hj (by simp [h11])
      have h14 := h.eq_of_parallel (g := g) (hr.w_mem hi.1) hK hN hc h12 hNc one_ne_zero h3 h13 hNg
        hNa
      have h15 := h.eq_of_parallel (g := g) hX hL hN h5 h9 hNa one_ne_zero h6 h10 hNg hNc
      have h16 := sign_eq_or_eq_neg hσ h7
      have h17 := h.between (g := g) (f := a) hv hK hL hvj h11 h7 (by signs) one_ne_zero hvg
        (Or.inr h13) h8 h9 h10 c
      signs
    by_cases hne : ∃ v ∈ 𝒱, v g = 1 ∧ v c = -X c
    · have hle : {v | v ∈ 𝒱 ∧ v g = 1 ∧ v c = -X c} ⊆ {v | v ∈ 𝒱 ∧ v g = 1 ∧ v a = σ} :=
        fun v hv => ⟨hv.1, hv.2.1, hsub v hv.1 hv.2.1 hv.2.2⟩
      have hlt : {v | v ∈ 𝒱 ∧ v g = 1 ∧ v c = -X c} ⊂ {v | v ∈ 𝒱 ∧ v g = 1 ∧ v a = σ} :=
        (Set.ssubset_iff_of_subset hle).2
          ⟨w i, ⟨hr.w_mem hi.1, h3, hwa⟩, fun h7 => hσ' (h7.2.2.symm.trans hc)⟩
      obtain ⟨e, he, h7, h8⟩ := ih _ (Set.ncard_lt_ncard hlt (Set.toFinite _)) c _ hcg hσ' rfl hne
      exact ⟨e, he, h7, hsub e he.1.1 h7 h8⟩
    · push Not at hne
      obtain ⟨e, -, he, -, h7, -, h8, -⟩ := h.exists_two_attached_of_empty hcg hσ' hne
        fun i hi => (hs i hi).elim
      exact ⟨e, he, h7, (h.eq_of_parallel (g := g) (hr.w_mem hi.1) he.1.1 hN hc h8 hNc one_ne_zero
        h3
        h7 hNg hNa).trans hwa⟩

/-- **A line without ordinary vertices** has at least three attached vertices. -/
theorem exists_three_attached (h : IsSignSystem 𝒱) (hag : a ≠ g) (hs : ∀ i, ¬IsSingle 𝒱 g i) :
    ∃ e₁ e₂ e₃, IsAttached 𝒱 g e₁ ∧ IsAttached 𝒱 g e₂ ∧ IsAttached 𝒱 g e₃ ∧ e₁ g = 1 ∧ e₂ g = 1 ∧
      e₃ g = 1 ∧ e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ := by
  -- a vertex that is not on a given line
  have hoff : ∀ a, a ≠ g → ∃ v ∈ 𝒱, v g = 1 ∧ v a ≠ 0 := by
    intro a hag
    obtain ⟨N, hN, hNg, hNa⟩ := h.exists_meet hag.symm
    obtain ⟨c, hca, hcg, hNc⟩ : ∃ c, c ≠ a ∧ c ≠ g ∧ N c = 0 := by
      by_contra! hcon
      refine hs a ⟨hag, fun X hX h1 h2 e he => ?_⟩
      by_contra! hne
      refine hcon e hne.2 hne.1 ?_
      rcases h.eq_or_eq_neg hX hN hag.symm h1 h2 hNg hNa with rfl | rfl
      · exact he
      · simp [he]
    obtain ⟨m, hm⟩ := h.exists_ne_zero hN
    obtain ⟨Z, w, hr⟩ := h.exists_rays hcg one_ne_zero hN hNg hNc
    obtain ⟨X, hX, h1, h2, h3⟩ := hr.exists_meet_a hm
    exact ⟨X, hX, h3, fun h4 => h.not_two_of_infinity hX hN h3 hNg hca h2 h4 hNc hNa⟩
  obtain ⟨v, hv, h1, h2⟩ := hoff a hag
  obtain ⟨u, hu, hug, -⟩ := h.exists_attached_on_side hs a (v a) hag h2 ⟨v, hv, h1, rfl⟩
  obtain ⟨i, hig, hui⟩ := h.exists_ne hu.1.1 g
  by_cases hempty : ∃ σ, σ ≠ 0 ∧ ∀ v ∈ 𝒱, v g = 1 → v i ≠ σ
  · obtain ⟨σ, hσ, h3⟩ := hempty
    obtain ⟨e₁, e₂, h4, h5, h6, h7, h8, h9, h10⟩ := h.exists_two_attached_of_empty hig hσ h3
      fun i hi => (hs i hi).elim
    obtain ⟨v, hv, h11, h12⟩ := hoff i hig
    obtain ⟨e₃, h13, h14, h15⟩ := h.exists_attached_on_side hs i (v i) hig h12 ⟨v, hv, h11, rfl⟩
    exact ⟨e₁, e₂, e₃, h4, h5, h13, h6, h7, h14, h10, fun h16 => h12 (by rw [← h15, ← h16, h8]),
      fun h16 => h12 (by rw [← h15, ← h16, h9])⟩
  · push Not at hempty
    obtain ⟨e₂, h4, h5, h6⟩ := h.exists_attached_on_side hs i 1 hig (by decide)
      (hempty 1 (by decide))
    obtain ⟨e₃, h7, h8, h9⟩ := h.exists_attached_on_side hs i (-1) hig (by decide)
      (hempty (-1) (by decide))
    refine ⟨u, e₂, e₃, hu, h4, h7, hug, h5, h8, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact absurd (hui.symm.trans h6) (by decide)
    · exact absurd (hui.symm.trans h9) (by decide)
    · exact absurd (h6.symm.trans h9) (by decide)

end IsSignSystem

end TopComb.OrdinaryPoints
