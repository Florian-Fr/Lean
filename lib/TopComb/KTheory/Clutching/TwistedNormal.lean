module

public import TopComb.KTheory.Clutching.TwistedPolar

@[expose] public section

/-!
# A normal form for `K(D(V), S(V))`

Atiyah, *K-Theory*, §2.6–2.7. Let `V` be a line bundle over a compact Hausdorff space `X`. Every
element of `K(D(V), S(V))` is the class of one difference element (`KRel.exists_eq_cls`); its
bundles are pulled back from `X` up to isomorphism, because `D(V)` contracts onto the zero
section, so it is the class of clutching data `(p, q, U)` over `S(V)`
(`TopComb.KTheory.SIso.exists_eq_cls`). Adding `(1 - p, 1 - p, 1 - p)` makes the source
trivial: the class is that of injective clutching data `ℂ^n → range q`
(`TopComb.KTheory.SMap.exists_eq_cls`).
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Set

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {N : ℕ} {P : Proj X N}

namespace SIso

omit [T2Space X] in
/-- A projection family on `D(V)` is unitarily equivalent to its pull-back from the zero
section. -/
theorem exists_iso_zeroSection {k : ℕ} (p : P.discBundle → Matrix (Fin k) (Fin k) ℂ)
    (hc : Continuous p) (h1 : ∀ d, p d * p d = p d) (h2 : ∀ d, (p d)ᴴ = p d) :
    ∃ v : P.discBundle → Matrix (Fin k) (Fin k) ℂ, Continuous v ∧
      (∀ d, (v d)ᴴ * v d = p d) ∧ ∀ d, v d * (v d)ᴴ = p (P.zeroSection (P.discProj d)) := by
  let Pp : Proj P.discBundle k := ⟨⟨p, hc⟩, h1, h2⟩
  let Pq : Proj P.discBundle k :=
    ⟨⟨fun d => p (P.zeroSection (P.discProj d)),
      hc.comp (P.zeroSection.comp P.discProj).continuous⟩, fun _ => h1 _, fun _ => h2 _⟩
  have hH : Pp.Homotopic Pq :=
    ⟨⟨⟨fun r => p (P.discContraction r), hc.comp P.discContraction.continuous⟩,
      fun _ => h1 _, fun _ => h2 _⟩, fun d => by
        change p (P.discContraction (0, d)) = p d
        rw [ContinuousMap.Homotopy.apply_zero]; rfl,
      fun d => by
        change p (P.discContraction (1, d)) = p (P.zeroSection (P.discProj d))
        rw [ContinuousMap.Homotopy.apply_one]; rfl⟩
  obtain ⟨-, -, v, hv, hv1, hv2⟩ := Proj.Homotopic.mvnEquiv hH
  exact ⟨v, hv, hv1, hv2⟩

/-- Every element of `K(D(V), S(V))` is the class of clutching data over `S(V)`. -/
theorem exists_eq_cls (ξ : KRel P.discBundle P.discRel) :
    ∃ (n m : ℕ) (L : SIso P (Fin n) (Fin m)), ξ = L.cls := by
  obtain ⟨n, m, L, rfl⟩ := KRel.exists_eq_cls P.isClosed_discRel ξ
  obtain ⟨s, hs, hs1, hs2⟩ :=
    exists_iso_zeroSection L.p L.continuous_p L.p_mul_self L.p_conjTranspose
  obtain ⟨t, ht, ht1, ht2⟩ :=
    exists_iso_zeroSection L.q L.continuous_q L.q_mul_self L.q_conjTranspose
  set L' := L.transport _ _ s t hs ht hs1 hs2 ht1 ht2
  refine ⟨n, m,
    { p := ⟨fun x => L.p (P.zeroSection x), L.continuous_p.comp P.zeroSection.continuous⟩
      q := ⟨fun x => L.q (P.zeroSection x), L.continuous_q.comp P.zeroSection.continuous⟩
      U := ⟨fun σ => L'.v (P.sphereToDiscRel σ), L'.continuous_v.comp
        P.sphereToDiscRel.continuous⟩
      p_mul_self := fun _ => L.p_mul_self _
      p_conjTranspose := fun _ => L.p_conjTranspose _
      q_mul_self := fun _ => L.q_mul_self _
      q_conjTranspose := fun _ => L.q_conjTranspose _
      U_left := fun σ => L'.v_left _
      U_right := fun σ => L'.v_right _ }, ?_⟩
  exact Triple.cls_eq_of_iso ((Triple.iso_transport L _ _ s t hs ht hs1 hs2 ht1 ht2).trans
    (Triple.Iso.of_eq (Triple.ext (fun _ => rfl) (fun _ => rfl) fun _ => rfl)))

end SIso

namespace SMap

/-- Every element of `K(D(V), S(V))` is the class of injective clutching data. -/
theorem exists_eq_cls (hP : P.IsLine) (ξ : KRel P.discBundle P.discRel) :
    ∃ (n m : ℕ) (A : SMap P (Fin n) (Fin m ⊕ Fin n)), ξ = A.cls := by
  obtain ⟨n, m, L, rfl⟩ := SIso.exists_eq_cls ξ
  have hp := L.p_mul_self
  have hpsa := L.p_conjTranspose
  have hk : ∀ x, (1 - L.p x) * (1 - L.p x) = 1 - L.p x := fun x => by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hp]; simp
  have hksa : ∀ x, (1 - L.p x)ᴴ = 1 - L.p x := fun x => by
    rw [conjTranspose_sub, hpsa, conjTranspose_one]
  have hpk : ∀ x, L.p x * (1 - L.p x) = 0 := fun x => by
    rw [Matrix.mul_sub, hp]; simp
  have hkp : ∀ x, (1 - L.p x) * L.p x = 0 := fun x => by
    rw [Matrix.sub_mul, hp]; simp
  have hUk : ∀ σ, L.U σ * (1 - L.p σ.1.1) = 0 := fun σ => by
    rw [Matrix.mul_sub, L.U_mul_p]; simp
  have hkU : ∀ σ, (1 - L.p σ.1.1) * (L.U σ)ᴴ = 0 := fun σ => by
    rw [← hksa, ← conjTranspose_mul, hUk, conjTranspose_zero]
  set K : C(X, Matrix (Fin n) (Fin n) ℂ) := ⟨fun x => 1 - L.p x, by fun_prop⟩
  set Q0 : SIso P (Fin n) (Fin n) := SIso.ofProj K hk hksa
  let L'' : SIso P (Fin n) (Fin m ⊕ Fin n) :=
    { p := 1
      q := (L.sum Q0).q
      U := ⟨fun σ => fromRows (L.U σ) (1 - L.p σ.1.1), by
        refine continuous_pi fun i => ?_
        rcases i with i | i
        · exact continuous_apply i |>.comp L.U.continuous
        · exact continuous_apply i |>.comp (K.continuous.comp P.sphereProj.continuous)⟩
      p_mul_self := fun _ => Matrix.mul_one 1
      p_conjTranspose := fun _ => conjTranspose_one
      q_mul_self := (L.sum Q0).q_mul_self
      q_conjTranspose := (L.sum Q0).q_conjTranspose
      U_left := fun σ => by
        change (fromRows (L.U σ) (1 - L.p σ.1.1))ᴴ * fromRows (L.U σ) (1 - L.p σ.1.1) = 1
        rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, L.U_left,
          hksa, hk]
        simp
      U_right := fun σ => by
        change fromRows (L.U σ) (1 - L.p σ.1.1) * (fromRows (L.U σ) (1 - L.p σ.1.1))ᴴ =
          fromBlocks (L.q σ.1.1) 0 0 (1 - L.p σ.1.1)
        rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols, L.U_right,
          hksa, hk, hUk, hkU] }
  have e : L.cls = L''.cls := by
    rw [← add_zero L.cls, ← SIso.cls_ofProj hP K hk hksa, ← SIso.cls_sum]
    refine SIso.cls_eq_of_iso _ _ ⟨fun x => fromCols (L.p x) (1 - L.p x), by
        refine continuous_pi fun i => continuous_pi fun j => ?_
        rcases j with j | j
        · exact (continuous_apply j).comp ((continuous_apply i).comp L.p.continuous)
        · exact (continuous_apply j).comp ((continuous_apply i).comp K.continuous)⟩
      (L.sum Q0).q (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun σ => ?_)
    · change (fromCols (L.p x) (1 - L.p x))ᴴ * fromCols (L.p x) (1 - L.p x) =
        fromBlocks (L.p x) 0 0 (1 - L.p x)
      rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, hpsa, hksa,
        hp, hk, hpk, hkp]
    · change fromCols (L.p x) (1 - L.p x) * (fromCols (L.p x) (1 - L.p x))ᴴ = 1
      rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, hpsa, hksa,
        hp, hk]
      simp
    · rw [(L.sum Q0).q_conjTranspose, (L.sum Q0).q_mul_self]
    · rw [(L.sum Q0).q_conjTranspose, (L.sum Q0).q_mul_self]
    · change fromRows (L.U σ) (1 - L.p σ.1.1) * fromCols (L.p σ.1.1) (1 - L.p σ.1.1) =
        fromBlocks (L.q σ.1.1) 0 0 (1 - L.p σ.1.1) *
          fromBlocks (L.U σ) 0 0 (1 - L.p σ.1.1)
      rw [fromRows_mul_fromCols, fromBlocks_multiply, L.U_mul_p, hUk, hkp, hk, L.q_mul_U]
      simp
  exact ⟨n, m, ofSIso hP L'' fun _ => rfl, by rw [e]; exact (cls_ofSIso hP L'' _).symm⟩

end SMap

end TopComb.KTheory
