module

public import TopComb.SerreGeneralGroups.SubcomplexTower
public import TopComb.SerreSecondPage.Pages

/-!
# The pages of the spectral sequence of a map of simplicial sets

The pages of the spectral sequence of the tower `TopComb.skeletalTower π` by functions on the
simplices.

* `TopComb.exists_filteredPageHom`: `E_r^{p,q}` is the quotient of `{x ∈ F^p | d x ∈ F^{p + r}}`, in
  degree `p + q`, by the elements `y + d w` with `y ∈ F^{p + 1}` and `w ∈ F^{p - r + 1}`, and `d_r`
  is induced by the coboundary;
* `TopComb.columnDegenerates_iff_filteredCochains`: the differentials on the column `p` vanish if
  and only if every `x ∈ F^p` with `d x ∈ F^{p + r}` can be corrected by an element of `F^{p + 1}`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k] {P : SSetPair.{0}} {B : SSet.{0}} {π : P.right ⟶ B}

theorem vanishesOn_pairSub {p n : ℕ} {x : P.right _⦋n⦌ → k} (hx : VanishesOn (stageSub π p) x) :
    VanishesOn (pairSub P) x := fun ρ hρ ↦ hx ρ (mem_stageSub.2 (Or.inr hρ))

theorem vanishesOn_stageSub_zero {n : ℕ} {x : P.right _⦋n⦌ → k} (hx : VanishesOn (pairSub P) x) :
    VanishesOn (stageSub π 0) x := fun ρ hρ ↦ by
  rcases mem_stageSub.1 hρ with h | h
  · rw [skeleton_zero] at h
    exact h.elim
  · exact hx ρ h

theorem relCocycles_le_filteredCochains (r n : ℕ) :
    relCocycles k P n ≤ filteredCochains k π r 0 n := fun x hx ↦
  ⟨vanishesOn_stageSub_zero hx.1, by rw [hx.2]; exact fun _ _ ↦ rfl⟩

/-- An element of `F^p` with coboundary in `F^{p + r}`, `1 ≤ r`, regarded as an element of `F^p`
with coboundary in `F^{p + 1}`. -/
def toOne {r p n : ℕ} (hr : 1 ≤ r) :
    filteredCochains k π r p n →ₗ[k] filteredCochains k π 1 p n :=
  Submodule.inclusion (filteredCochains_anti hr)

variable (k π) in
/-- The relative cochains `x ∈ F^p` with `d x ∈ F^{p + r}` and their functions of values. -/
def pageCochainsEquiv (r p n : ℕ) :
    (skeletalTower k π).pageCochains r p n ≃ₗ[k] filteredCochains k π r p n :=
  LinearEquiv.ofBijective ((relValues P n).restrict fun x hx ↦
    (relValues_mem_filteredCochains_iff x).2 hx) ⟨fun x y h ↦
      Subtype.ext (relValues_injective (congrArg Subtype.val h)), fun x ↦ by
        obtain ⟨y, hy⟩ := exists_relValues_eq (vanishesOn_pairSub x.2.1)
        exact ⟨⟨y, (relValues_mem_filteredCochains_iff y).1 (hy ▸ x.2)⟩, Subtype.ext hy⟩⟩

theorem pageCochainsEquiv_coe {r p n : ℕ} (x : (skeletalTower k π).pageCochains r p n) :
    (pageCochainsEquiv k π r p n x).1 = relValues P n x.1 := rfl

theorem exists_res_iff_isRelCobd {p s : ℕ} {t : ℤ} (hs : (t + 1).toNat = s) {n : ℕ}
    (x : (relCochains k P).X n) :
    (∃ w : (relCochains k P).X (n - 1), ((skeletalTower k π).res t).f (n - 1) w = 0 ∧
      ((skeletalTower k π).res p).f n (x - (relCochains k P).d (n - 1) n w) = 0) ↔
    ∃ y, VanishesOn (stageSub π (p + 1)) y ∧ IsRelCobd (stageSub π s) (relValues P n x - y) := by
  have hp : ((p : ℤ) + 1).toNat = p + 1 := by omega
  simp_rw [skeletalTower_res_eq_zero_iff, hp, hs]
  simp only [map_sub]
  cases n with
  | zero =>
    have h₀ (w : (relCochains k P).X (0 - 1)) : (relCochains k P).d (0 - 1) 0 w = 0 := by
      rw [(relCochains k P).shape _ _ (by simp)]
      rfl
    simp only [h₀, map_zero, sub_zero]
    constructor
    · rintro ⟨-, -, h⟩
      exact ⟨_, h, by rw [sub_self]; exact isRelCobd_zero _⟩
    · rintro ⟨y, hy, h⟩
      refine ⟨0, by rw [map_zero]; exact fun _ _ ↦ rfl, ?_⟩
      rwa [sub_eq_zero.1 h]
  | succ n =>
    constructor
    · rintro ⟨w, hw, h⟩
      exact ⟨_, h, _, hw, by rw [sub_sub_cancel]; exact (relValues_d w).symm⟩
    · rintro ⟨y, hy, w, hw, h⟩
      obtain ⟨w, rfl⟩ := exists_relValues_eq (vanishesOn_pairSub hw)
      refine ⟨w, hw, ?_⟩
      have h₁ := relValues_d w
      rw [h] at h₁
      change VanishesOn _ (relValues P (n + 1) x -
        relValues P (n + 1) ((relCochains k P).d n (n + 1) w))
      rwa [h₁, sub_sub_cancel]

variable (k π) in
/-- **The pages of the spectral sequence.** For `r ≥ 1` there are surjective homomorphisms `φ` from
`{x ∈ F^p | d x ∈ F^{p + r}}`, in degree `n = p + q`, onto `E_r^{p,q}`, with `φ x = 0` if and only
if `x = y + d w` for some `y ∈ F^{p + 1}` and `w ∈ F^{p - r + 1}`, and `d_r (φ x) = φ (d x)`. -/
theorem exists_filteredPageHom (r : ℕ) (hr : 1 ≤ r) :
    ∃ φ : ∀ (p q n : ℕ), q + p = n → (filteredCochains k π r p n →ₗ[k]
        ((skeletalTower k π).spectralSequence.page r (by exact_mod_cast hr)).X ((p : ℤ), (q : ℤ))),
      (∀ (p q n : ℕ) (h : q + p = n), Function.Surjective (φ p q n h)) ∧
      (∀ (p q n : ℕ) (h : q + p = n) x, φ p q n h x = 0 ↔ ∃ y, VanishesOn (stageSub π (p + 1)) y ∧
        IsRelCobd (stageSub π (p + 1 - r)) (x.1 - y)) ∧
      ∀ (p q n : ℕ) (h : q + p = n) x (q' : ℕ) (h' : q' + (p + r) = n + 1),
        ((skeletalTower k π).spectralSequence.page r (by exact_mod_cast hr)).d ((p : ℤ), (q : ℤ))
            (((p + r : ℕ) : ℤ), (q' : ℤ)) (φ p q n h x) =
          φ (p + r) q' (n + 1) h'
            ⟨simplexCobd _ n x.1, simplexCobd_mem_filteredCochains x.2 r⟩ := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := (skeletalTower k π).exists_pageHom_nat r (by exact_mod_cast hr)
  let ψ (p q n : ℕ) (h : q + p = n) : filteredCochains k π r p n →ₗ[k]
      ((skeletalTower k π).spectralSequence.page r (by exact_mod_cast hr)).X
        ((p : ℤ), (q : ℤ)) := by
    subst h
    exact φ p q ∘ₗ (pageCochainsEquiv k π r p (q + p)).symm.toLinearMap
  have hψ (p q n : ℕ) (h : q + p = n) (x : filteredCochains k π r p n)
      (y : (skeletalTower k π).pageCochains r p (q + p)) (hxy : ∀ ρ, relValues P (q + p) y.1 ρ =
        x.1 (h ▸ ρ)) : ψ p q n h x = φ p q y := by
    subst h
    refine congrArg (φ p q) ((LinearEquiv.symm_apply_eq _).2 (Subtype.ext (funext fun ρ ↦ ?_)))
    exact (hxy ρ).symm
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro p q n h
    subst h
    exact (h₁ p q).comp (pageCochainsEquiv k π r p (q + p)).symm.surjective
  · intro p q n h x
    subst h
    obtain ⟨x, rfl⟩ := (pageCochainsEquiv k π r p (q + p)).surjective x
    rw [hψ p q _ rfl _ x (fun _ ↦ rfl), h₂]
    exact exists_res_iff_isRelCobd (by omega) x.1
  · intro p q n h x q' h'
    subst h
    obtain ⟨x, rfl⟩ := (pageCochainsEquiv k π r p (q + p)).surjective x
    have hy : (relCochains k P).d (q + p) (q' + (p + r)) x.1 ∈
        (skeletalTower k π).pageCochains r (p + r : ℕ) (q' + (p + r)) :=
      (skeletalTower k π).d_mem_pageCochains_of_eq x.2 (by push_cast; ring) h'
    rw [hψ p q _ rfl _ x (fun _ ↦ rfl), hψ (p + r) q' _ h' _ ⟨_, hy⟩]
    · exact h₃ p q x (p + r) q' ⟨_, hy⟩ (by push_cast; ring) h' rfl
    · have key : ∀ m (hm : m = q + p + 1) (ρ : P.right _⦋m⦌),
          relValues P m ((relCochains k P).d (q + p) m x.1) ρ =
            simplexCobd P.right (q + p) (relValues P (q + p) x.1) (hm ▸ ρ) := by
        rintro _ rfl ρ
        exact congrFun (relValues_d x.1) ρ
      exact key _ h'

theorem columnDegenerates_iff_filteredCochains (p : ℕ) :
    (skeletalTower k π).ColumnDegenerates p ↔ ∀ (r n : ℕ), 2 ≤ r →
      ∀ x ∈ filteredCochains k π r p n, ∃ y, VanishesOn (stageSub π (p + 1)) y ∧
        VanishesOn (stageSub π (p + r + 1)) (simplexCobd _ n (x - y)) := by
  have hp : ((p : ℤ) + 1).toNat = p + 1 := by omega
  have hpr (r : ℕ) : ((p : ℤ) + r + 1).toNat = p + r + 1 := by omega
  rw [RestrictionTower.columnDegenerates_iff]
  constructor
  · intro h r n hr x hx
    obtain ⟨x, rfl⟩ := exists_relValues_eq (vanishesOn_pairSub hx.1)
    obtain ⟨h₁, h₂⟩ := RestrictionTower.mem_pageCochains_iff _ |>.1
      ((relValues_mem_filteredCochains_iff x).1 hx)
    obtain ⟨y, hy, hxy⟩ := h r (by exact_mod_cast hr) n x h₁ h₂
    rw [skeletalTower_res_eq_zero_iff, hp] at hy
    rw [skeletalTower_res_eq_zero_iff, hpr, relValues_d, map_sub] at hxy
    exact ⟨_, hy, hxy⟩
  · intro h r hr n x h₁ h₂
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r by omega)
    obtain ⟨y, hy, hxy⟩ := h r n (by exact_mod_cast hr) _
      ((relValues_mem_filteredCochains_iff x).2 ((RestrictionTower.mem_pageCochains_iff _).2
        ⟨h₁, h₂⟩))
    obtain ⟨y, rfl⟩ := exists_relValues_eq (vanishesOn_pairSub hy)
    refine ⟨y, ?_, ?_⟩
    · rwa [skeletalTower_res_eq_zero_iff, hp]
    · rwa [skeletalTower_res_eq_zero_iff, hpr, relValues_d, map_sub]

theorem columnDegenerates_of_neg {p : ℤ} (hp : p < 0) :
    (skeletalTower k π).ColumnDegenerates p := by
  rw [RestrictionTower.columnDegenerates_iff]
  intro r _ n x _ _
  refine ⟨x, ?_, by rw [sub_self, map_zero, map_zero]⟩
  rw [(isZero_skeletalTower_obj k π hp).eq_of_tgt ((skeletalTower k π).res p) 0]
  rfl

theorem degenerates_iff_columnDegenerates :
    (skeletalTower k π).Degenerates ↔ ∀ p : ℕ, (skeletalTower k π).ColumnDegenerates p := by
  refine ⟨fun h p ↦ h.column p, fun h r hr ⟨p, q⟩ b ↦ ?_⟩
  rcases lt_or_ge p 0 with hp | hp
  · exact columnDegenerates_of_neg hp r hr q b
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    exact h p r hr q b

end TopComb
