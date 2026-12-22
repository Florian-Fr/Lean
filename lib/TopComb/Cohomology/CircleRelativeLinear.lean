module

public import TopComb.Cohomology.CircleBorel

/-!
# A dimension estimate for a ladder of exact sequences

For a map of cohomology sequences, the kernel in degree n and the
cokernel one degree lower account together for the relative group in
degree n. This file controls their combined dimension, even when neither
row of the ladder is degreewise finite. The cokernel at the middle of
the ladder must be counted only once.
-/

@[expose] public section

noncomputable section

open Module

namespace TopComb.CircleRelative

variable {k : Type} [Field k]

/-- A dimension bound that also asserts finite dimensionality. -/
def AtMost (k : Type) [Field k] (M : Type) [AddCommGroup M] [Module k M] (n : ℕ) : Prop :=
  FiniteDimensional k M ∧ finrank k M ≤ n

section Basic

variable {M N P Q : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
    [Module k M] [Module k N] [Module k P] [Module k Q] {n r : ℕ}

theorem AtMost.inject (h : AtMost k N n) (f : M →ₗ[k] N) (hf : Function.Injective f) :
    AtMost k M n := by
  have := h.1
  exact ⟨Module.Finite.of_injective _ hf, (LinearMap.finrank_le_finrank_of_injective hf).trans h.2⟩

theorem AtMost.equiv (h : AtMost k M n) (e : M ≃ₗ[k] N) : AtMost k N n :=
  h.inject e.symm.toLinearMap e.symm.injective

theorem AtMost.prod (h : AtMost k M n) (h' : AtMost k N r) : AtMost k (M × N) (n + r) := by
  have := h.1
  have := h'.1
  exact ⟨inferInstance, by rw [finrank_prod]; exact Nat.add_le_add h.2 h'.2⟩

theorem AtMost.zero [Subsingleton M] : AtMost k M 0 :=
  ⟨inferInstance, le_of_eq finrank_zero_of_subsingleton⟩

/-- The cokernel of a linear map. -/
abbrev Coker (u : M →ₗ[k] N) := N ⧸ LinearMap.range u

/-- A linear choice of preimages on the range of a linear map,
extended linearly to the whole target. -/
theorem exists_lift (u : M →ₗ[k] N) :
    ∃ v : N →ₗ[k] M, ∀ y ∈ LinearMap.range u, u (v y) = y := by
  obtain ⟨a, ha⟩ := u.rangeRestrict.exists_rightInverse_of_surjective u.range_rangeRestrict
  obtain ⟨b, hb⟩ := u.range.subtype.exists_leftInverse_of_injective u.range.ker_subtype
  refine ⟨a.comp b, fun y hy => ?_⟩
  have hby : b y = ⟨y,hy⟩ := LinearMap.congr_fun hb ⟨y,hy⟩
  rw [LinearMap.comp_apply, hby]
  exact congrArg Subtype.val (LinearMap.congr_fun ha ⟨y,hy⟩)

theorem exists_project (u : M →ₗ[k] N) :
    ∃ v : M →ₗ[k] LinearMap.ker u, ∀ x, u x = 0 → (v x).val = x := by
  obtain ⟨b, hb⟩ := u.ker.subtype.exists_leftInverse_of_injective u.ker.ker_subtype
  exact ⟨b, fun x hx => congrArg Subtype.val (LinearMap.congr_fun hb ⟨x,hx⟩)⟩

theorem exists_repr (u : M →ₗ[k] N) :
    ∃ v : Coker u →ₗ[k] N, ∀ y, u.range.mkQ (v y) = y := by
  obtain ⟨a, ha⟩ := u.range.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr u.range.mkQ_surjective)
  exact ⟨a, fun y => LinearMap.congr_fun ha y⟩

/-- Transport of a kernel under a commuting square of isomorphisms. -/
def kerEquiv {u : M →ₗ[k] N} {v : P →ₗ[k] Q} (e : M ≃ₗ[k] P) (f : N ≃ₗ[k] Q)
    (h : ∀ x, v (e x) = f (u x)) : LinearMap.ker u ≃ₗ[k] LinearMap.ker v :=
  e.ofSubmodules _ _ (by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
      LinearMap.mem_ker, h, map_eq_zero_iff _ f.injective])

/-- Transport of a cokernel under a commuting square of isomorphisms. -/
def cokerEquiv {u : M →ₗ[k] N} {v : P →ₗ[k] Q} (e : M ≃ₗ[k] P) (f : N ≃ₗ[k] Q)
    (h : ∀ x, v (e x) = f (u x)) : Coker u ≃ₗ[k] Coker v :=
  Submodule.Quotient.equiv _ _ f (by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨e y,h y⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := e.surjective y
      exact ⟨u z, ⟨z,rfl⟩, (h z).symm⟩)

end Basic

section Ladder

variable {T A U V B W T' A' U' V' B' W' : ModuleCat.{0} k}

/-- Two exact rows of six terms with commuting vertical maps.
At the fifth term the kernel, together with the cokernel two terms
earlier in the same family, is bounded by the analogous data for
the other two families. -/
theorem ladder
    {t : T →ₗ[k] T'} {a : A →ₗ[k] A'} {u : U →ₗ[k] U'}
    {v : V →ₗ[k] V'} {b : B →ₗ[k] B'} {w : W →ₗ[k] W'}
    (f : T →ₗ[k] A) (g : A →ₗ[k] U) (d : U →ₗ[k] V) (j : V →ₗ[k] B) (l : B →ₗ[k] W)
    (f' : T' →ₗ[k] A') (g' : A' →ₗ[k] U') (d' : U' →ₗ[k] V') (j' : V' →ₗ[k] B')
    (l' : B' →ₗ[k] W')
    (et : ∀ x, f' (t x) = a (f x)) (ea : ∀ x, g' (a x) = u (g x))
    (eu : ∀ x, d' (u x) = v (d x)) (ev : ∀ x, j' (v x) = b (j x))
    (eb : ∀ x, l' (b x) = w (l x))
    (hd : Function.Exact g d) (hj : Function.Exact d j) (hl : Function.Exact j l)
    (hg' : Function.Exact f' g') (hd' : Function.Exact g' d') (hj' : Function.Exact d' j')
    {s r : ℕ} (hT : AtMost k (LinearMap.ker v × Coker t) s)
    (hU : AtMost k (LinearMap.ker w × Coker u) r) :
    AtMost k (LinearMap.ker b × Coker a) (s + r) := by
  obtain ⟨J,hJ⟩ := exists_lift j
  obtain ⟨D,hD⟩ := exists_lift d'
  obtain ⟨F,hF⟩ := exists_lift f'
  obtain ⟨G,hG⟩ := exists_lift g
  obtain ⟨Z,hZ⟩ := exists_lift u
  obtain ⟨R,hR⟩ := exists_repr a
  obtain ⟨P,hP⟩ := exists_project v
  let Y := LinearMap.ker b × Coker a
  let y : Y →ₗ[k] B := b.ker.subtype.comp (LinearMap.fst _ _ _)
  let x : Y →ₗ[k] A' := R.comp (LinearMap.snd _ _ _)
  let y₀ := J.comp y
  let q := (D.comp (v.comp y₀)) + g'.comp x
  let z := Z.comp q
  let y₁ := P.comp (y₀ - d.comp z)
  let x₁ := t.range.mkQ.comp (F.comp (x - a.comp (G.comp z)))
  let y₂ : Y →ₗ[k] LinearMap.ker w := (l.comp y).codRestrict _ (by
    intro m
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← eb, show b (y m) = 0 from m.1.2, map_zero])
  refine (hT.prod hU).inject ((y₁.prod x₁).prod (y₂.prod (u.range.mkQ.comp q)))
    ((injective_iff_map_eq_zero _).2 fun m hm => ?_)
  have hm₁ : P (y₀ m - d (z m)) = 0 := congrArg (fun a => a.1.1) hm
  have hm₂ : t.range.mkQ (F (x m - a (G (z m)))) = 0 := congrArg (fun a => a.1.2) hm
  have hm₃ : l (y m) = 0 := congrArg (fun a => a.2.1.val) hm
  have hm₄ : u.range.mkQ (q m) = 0 := congrArg (fun a => a.2.2) hm
  have hy₀ : j (y₀ m) = y m := hJ _ ((hl _).mp hm₃)
  have hdv : d' (D (v (y₀ m))) = v (y₀ m) := hD _ ((hj' _).mp (by
    rw [ev, hy₀]; exact m.1.2))
  have hz : u (z m) = q m := hZ _ ((Submodule.Quotient.mk_eq_zero _).mp hm₄)
  have hv : v (y₀ m - d (z m)) = 0 := by
    rw [map_sub, ← eu, hz, show q m = D (v (y₀ m)) + g' (x m) from rfl,
      map_add, hdv, (hd' _).mpr ⟨x m,rfl⟩, add_zero, sub_self]
  have hyz : y₀ m = d (z m) :=
    sub_eq_zero.mp ((hP _ hv).symm.trans (congrArg Subtype.val hm₁))
  have hy : y m = 0 := by rw [← hy₀, hyz]; exact (hj _).mpr ⟨z m,rfl⟩
  have hy' : y₀ m = 0 := by change J (y m) = 0; rw [hy, map_zero]
  have hq : q m = g' (x m) := by
    change D (v (y₀ m)) + g' (x m) = _
    rw [hy', map_zero, map_zero, zero_add]
  have hg : g (G (z m)) = z m := hG _ ((hd _).mp (hyz.symm.trans hy'))
  have hs : g' (x m - a (G (z m))) = 0 := by rw [map_sub, ea, hg, hz, hq, sub_self]
  obtain ⟨o,ho⟩ := (Submodule.Quotient.mk_eq_zero _).mp hm₂
  have ho' := hF _ ((hg' _).mp hs)
  rw [← ho, et] at ho'
  have hx : x m ∈ a.range := ⟨f o + G (z m), by rw [map_add, ho', sub_add_cancel]⟩
  exact Prod.ext (Subtype.ext hy) ((hR m.2).symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr hx))

end Ladder

end TopComb.CircleRelative
