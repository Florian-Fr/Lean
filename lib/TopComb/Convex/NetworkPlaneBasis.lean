module

public import TopComb.Convex.NetworkRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The directions of a two-dimensional network face

Fix a facet `e` of a two-dimensional face `F`. A potential constant on the
edges of `F` takes at most three independent values. Two indicator functions
separating the three classes give coordinates in which the edge differences
are the differences of pairs among `(0,0)`, `(1,0)` and `(0,1)`.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TopComb.Network.Plane

variable {V E : Type*} {G : Network V E} {h : E → ℝ} {F : Finset E} {e i j k : E}

/-- The two indicator potentials, with the first constant on `e`. -/
structure Basis (G : Network V E) (F : Finset E) (e : E) where
  u : V → ℝ
  v : V → ℝ
  hu : G.Free F u
  hv : G.Free F v
  ue : G.grad u e = 0
  ve : G.grad v e = 1
  dirs : ∀ i, (G.grad u i = 0 ∧ (G.grad v i = 0 ∨ G.grad v i = 1 ∨ G.grad v i = -1)) ∨
    (G.grad u i = 1 ∧ (G.grad v i = 0 ∨ G.grad v i = -1)) ∨
    (G.grad u i = -1 ∧ (G.grad v i = 0 ∨ G.grad v i = 1))
  span : ∀ p, G.Free F p → ∃ a b : ℝ, ∀ i, G.grad p i = a * G.grad u i + b * G.grad v i

private def aug (G : Network V E) (D : Finset E) (o t : V) :
    (V → ℝ) →ₗ[ℝ] (Option (Option D) → ℝ) where
  toFun p a := a.elim (p t) (G.values D o p)
  map_add' p r := by
    ext a
    cases a <;> simp
  map_smul' c p := by
    ext a
    cases a <;> simp

private theorem aug_surj {D : Finset E} (hs : G.Simple h) (hd : G.Valid h D)
    (o t : V) (u : V → ℝ) (hu : G.Free D u) (ho : u o = 0) (ht : u t = 1) :
    Function.Surjective (aug G D o t) := by
  intro y
  obtain ⟨p, hp⟩ := hs.surj hd o (fun j => y (some j))
  have hz : G.values D o u = 0 := by
    ext j
    rcases j with _|⟨i,hi⟩
    · exact ho
    · exact hu _ hi
  refine ⟨p + (y none - p t) • u, ?_⟩
  ext j
  cases j with
  | none =>
    change p t + (y none - p t) * u t = y none
    rw [ht]
    ring
  | some j =>
    change (G.values D o (p + (y none - p t) • u)) j = _
    rw [map_add, map_smul, hp, hz, smul_zero, add_zero]

section

variable [Fintype V]

private theorem spanning (hs : G.Simple h) (he : G.Valid h (insert e F)) (hen : e ∉ F)
    (hc : F.card + 3 = Fintype.card V) (t : V) (u v : V → ℝ)
    (hu : G.Free (insert e F) u) (hv : G.Free F v) (ho : u (G.src e) = 0) (ht : u t = 1)
    (ve : G.grad v e = 1) (p : V → ℝ) (hp : G.Free F p) :
    ∃ a b : ℝ, ∀ i, G.grad p i = a * G.grad u i + b * G.grad v i := by
  have hinj : Function.Injective (aug G (insert e F) (G.src e) t) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [card_insert_of_notMem hen, ← hc])).mpr
      (aug_surj hs he (G.src e) t u hu ho ht)
  let b := G.grad p e
  let c := p (G.src e) - b * v (G.src e)
  let a := p t - b * v t - c
  let w : V → ℝ := fun z => a * u z + b * v z + c
  have hw (i : E) : G.grad w i = a * G.grad u i + b * G.grad v i := by
    simp only [grad, w]
    ring
  have hpeq : p = w := by
    apply hinj
    ext j
    rcases j with _|(_|⟨i,hi⟩)
    · change p t = w t
      simp only [w, a, ht]
      ring
    · change p (G.src e) = w (G.src e)
      simp only [w, c, ho]
      ring
    · change G.grad p i = G.grad w i
      rw [hw, hu i hi, mul_zero, zero_add]
      rcases mem_insert.mp hi with rfl|hi'
      · rw [ve, mul_one]
      · rw [hp i hi', hv i hi', mul_zero]
  exact ⟨a, b, fun i => (congrArg (fun q => G.grad q i) hpeq).trans (hw i)⟩


variable [Fintype E]

/-- Choose a pair of coordinates anchored at the facet `e`. -/
theorem basis_exists (hs : G.Simple h) (hc : F.card + 3 = Fintype.card V)
    (he : e ∈ G.link h F) : Nonempty (Basis G F e) := by
  obtain ⟨hen, he⟩ := (G.mem_link).mp he
  obtain ⟨p, hp, a, b, hab⟩ := G.exists_free (insert e F)
    (by rw [card_insert_of_notMem hen]; omega)
  have ht : ∃ t, p t ≠ p (G.src e) := by
    by_contra! hn
    exact hab ((hn a).trans (hn b).symm)
  obtain ⟨t, ht⟩ := ht
  let u (x : V) : ℝ := if p x = p (G.src e) then 0 else 1
  have hu : G.Free (insert e F) u := by
    intro i hi
    have hi' : p (G.dst i) = p (G.src i) := sub_eq_zero.mp (hp i hi)
    simp [grad, u, hi']
  have ho : u (G.src e) = 0 := by simp [u]
  have ht' : u t = 1 := by simp [u, ht]
  have hue := hu e (mem_insert_self _ _)
  have hud : u (G.dst e) = 0 := (sub_eq_zero.mp hue).trans ho
  obtain ⟨q, hq⟩ := hs _ he (fun i => if i = e then -1 else 0)
  have hqe : q (G.dst e) ≠ q (G.src e) := by
    have h := hq e (mem_insert_self _ _)
    simp [grad] at h
    linarith
  let v (x : V) : ℝ := if u x = 0 ∧ q x = q (G.dst e) then 1 else 0
  have hve : G.grad v e = 1 := by simp [grad, v, hud, ho, hqe.symm]
  have hv : G.Free F v := by
    intro i hi
    have h₁ := hq i (mem_insert_of_mem hi)
    have hine : i ≠ e := by rintro rfl; contradiction
    simp only [ite_eq_right hine, zero_add, grad, sub_eq_zero] at h₁
    have h₂ : u (G.dst i) = u (G.src i) := sub_eq_zero.mp (hu _ (mem_insert_of_mem hi))
    simp [grad, v, h₁, h₂]
  refine ⟨u, v, fun i hi => hu i (mem_insert_of_mem hi), hv, hue, hve, ?_,
    spanning hs he hen hc t u v hu hv ho ht' hve⟩
  have hpairs (x : V) :
      u x = 0 ∧ v x = 0 ∨ u x = 0 ∧ v x = 1 ∨ u x = 1 ∧ v x = 0 := by
    have h01 : u x = 0 ∨ u x = 1 := by unfold u; split <;> simp
    rcases h01 with h0|h1
    · by_cases h : q x = q (G.dst e) <;> simp [v, h0, h]
    · simp [v, h1]
  intro i
  rcases hpairs (G.dst i) with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;>
    rcases hpairs (G.src i) with ⟨hc,hd⟩|⟨hc,hd⟩|⟨hc,hd⟩ <;>
    norm_num [grad, ha, hb, hc, hd]


end

private theorem prescribe (hs : G.Simple h) {D : Finset E} (hd : G.Valid h D) (hf : F ⊆ D)
    (x : E → ℝ) : ∃ p, G.Free F p ∧ ∀ i ∈ D, i ∉ F → G.grad p i = x i := by
  obtain ⟨p,hp⟩ := hs D hd (fun i => if i ∈ F then 0 else -x i)
  refine ⟨p, fun i hi => ?_, fun i hi hn => ?_⟩
  · simpa [hi] using hp i (hf hi)
  have h := hp i hi
  rw [ite_eq_right hn] at h
  linarith

variable [Fintype E] (B : Basis G F e) (hs : G.Simple h)
include B hs

theorem nonzero (hi : i ∈ G.link h F) (hi₁ : G.grad B.u i = 0)
    (hi₂ : G.grad B.v i = 0) : False := by
  obtain ⟨hin, hi⟩ := (G.mem_link).mp hi
  obtain ⟨p, hp, hq⟩ := prescribe hs hi (subset_insert i F) (fun _ => 1)
  obtain ⟨a,b,hab⟩ := B.span p hp
  have he := hab i
  rw [hi₁, hi₂, hq i (mem_insert_self _ _) hin] at he
  norm_num at he

theorem same (hi : i ∈ G.link h F) (hj : j ∈ G.link h F)
    (hu : G.grad B.u i = G.grad B.u j) (hv : G.grad B.v i = G.grad B.v j) : i = j := by
  have hrel (p : V → ℝ) (hp : G.Free F p) : G.grad p i = G.grad p j := by
    obtain ⟨a,b,hab⟩ := B.span p hp
    rw [hab i, hab j, hu, hv]
  obtain ⟨hin, p, hpn, hp⟩ := (G.mem_link).mp hi
  obtain ⟨hjn, q, hqn, hq⟩ := (G.mem_link).mp hj
  have hvij : G.Valid h (insert i (insert j F)) := by
    have hd : G.Free F (p - q) := by
      intro a ha
      have h₁ := hp a (mem_insert_of_mem ha)
      have h₂ := hq a (mem_insert_of_mem ha)
      simp only [grad, Pi.sub_apply] at h₁ h₂ ⊢
      linarith only [h₁, h₂]
    have he := hrel _ hd
    have hpi := hp i (mem_insert_self _ _)
    have hqj := hq j (mem_insert_self _ _)
    have hqi := hqn i
    have hpj := hpn j
    refine ⟨p, hpn, fun a ha => ?_⟩
    rcases mem_insert.mp ha with rfl|ha
    · exact hpi
    rcases mem_insert.mp ha with rfl|ha
    · simp only [grad, Pi.sub_apply] at he hpi hqj hqi hpj ⊢
      linarith only [he, hpi, hqj, hqi, hpj]
    exact hp a (mem_insert_of_mem ha)
  obtain ⟨r,hr,hr'⟩ := prescribe hs hvij
    (show F ⊆ insert i (insert j F) from fun _ ha => mem_insert_of_mem (mem_insert_of_mem ha))
    (fun a => if a = i then 1 else 0)
  have eq := hrel _ hr
  rw [hr' i (mem_insert_self _ _) hin, hr' j (mem_insert_of_mem (mem_insert_self _ _)) hjn] at eq
  by_contra hne
  simp [Ne.symm hne] at eq

theorem not_opposite (hi : i ∈ G.link h F) (hj : j ∈ G.link h F)
    (hij : G.Valid h (insert i (insert j F))) (hu : G.grad B.u i + G.grad B.u j = 0)
    (hv : G.grad B.v i + G.grad B.v j = 0) : False := by
  obtain ⟨hin,_⟩ := (G.mem_link).mp hi
  obtain ⟨hjn,_⟩ := (G.mem_link).mp hj
  obtain ⟨p,hp,hp'⟩ := prescribe hs hij
    (show F ⊆ insert i (insert j F) from fun _ ha => mem_insert_of_mem (mem_insert_of_mem ha))
    (fun _ => 1)
  obtain ⟨a,b,hab⟩ := B.span p hp
  have h₁ := hab i
  have h₂ := hab j
  rw [hp' i (mem_insert_self _ _) hin] at h₁
  rw [hp' j (mem_insert_of_mem (mem_insert_self _ _)) hjn] at h₂
  linarith only [h₁,h₂,congrArg (a * ·) hu,congrArg (b * ·) hv]


/-- A sum of the normals of two incident facets cannot be another facet
normal. Tightness of all three constraints would violate simplicity. -/
theorem not_sum (hi : i ∈ G.link h F) (hj : j ∈ G.link h F) (hk : k ∈ G.link h F)
    (hij : G.Valid h (insert i (insert j F)))
    (hu : G.grad B.u i + G.grad B.u j = G.grad B.u k)
    (hv : G.grad B.v i + G.grad B.v j = G.grad B.v k) : False := by
  have hrel (p : V → ℝ) (hp : G.Free F p) :
      G.grad p i + G.grad p j = G.grad p k := by
    obtain ⟨a,b,hab⟩ := B.span p hp
    rw [hab i, hab j, hab k, ← hu, ← hv]
    ring
  obtain ⟨hin,_⟩ := (G.mem_link).mp hi
  obtain ⟨hjn,_⟩ := (G.mem_link).mp hj
  obtain ⟨hkn, q, hqn, hq⟩ := (G.mem_link).mp hk
  obtain ⟨p,hpn,hp⟩ := hij
  have hvijk : G.Valid h (insert k (insert i (insert j F))) := by
    have hd : G.Free F (p - q) := by
      intro a ha
      have h₁ := hp a (mem_insert_of_mem (mem_insert_of_mem ha))
      have h₂ := hq a (mem_insert_of_mem ha)
      simp only [grad, Pi.sub_apply] at h₁ h₂ ⊢
      linarith only [h₁, h₂]
    have he := hrel _ hd
    have hpi := hp i (mem_insert_self _ _)
    have hpj := hp j (mem_insert_of_mem (mem_insert_self _ _))
    have hqk := hq k (mem_insert_self _ _)
    have hqi := hqn i
    have hqj := hqn j
    have hpk := hpn k
    refine ⟨p, hpn, fun a ha => ?_⟩
    rcases mem_insert.mp ha with rfl|ha
    · simp only [grad, Pi.sub_apply] at he hpi hpj hqk hqi hqj hpk ⊢
      linarith only [he, hpi, hpj, hqk, hqi, hqj, hpk]
    exact hp a ha
  obtain ⟨r,hr,hr'⟩ := prescribe hs hvijk
    (show F ⊆ insert k (insert i (insert j F)) from fun _ ha =>
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem ha))) (fun _ => 1)
  have eq := hrel _ hr
  rw [hr' i (mem_insert_of_mem (mem_insert_self _ _)) hin,
    hr' j (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) hjn,
    hr' k (mem_insert_self _ _) hkn] at eq
  norm_num at eq

end TopComb.Network.Plane
