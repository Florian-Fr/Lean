import RandomThresholds.LMRelativeFamilies
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds

theorem lmSmallRelative_weight {n L q j H : ℕ} {κ : Type}
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n)))
    {ν ν' c E U : ℝ} (hn : 1≤n) (hc : 0<c) (hc1 : c≤1) (hν : 0<ν) (hν' : ν≤ν')
    (hTop : smallBoundaryCut (ν'*c^2) (Real.log (n:ℝ)) q j → (Nat.card (LMSmallAlphabet L q j H):ℝ)≤ν^q*Real.exp (E*((j:ℝ)+H+1)*U))
    (hchild : (∑ y∈firstRoleCandidates F C,(scaledParam 2 c n:ℝ)^(firstRoleCandidate C y).tests.card)≤(ν'/ν)*n) :
    ∑ x∈lmSmallRelativeFamily L (ν'*c^2) F C q j H,
      (scaledParam 2 c n:ℝ)^(lmSmallRelativeTests L C x).card≤
      smallBoundaryTerm 2 (ν'*c^2) c E (Real.log (n:ℝ)) U q j H := by
  letI (q j H : ℕ) : Fintype (LMSmallAlphabet L q j H) := Fintype.ofFinite _
  let p := scaledParam 2 c n
  let r := 2*q+H-(j+2)
  let η := LMSmallAlphabet L q j H
  let top := lmSmallTopTests L C q j H
  let G := relativeGoodBin q r id {t : Finset (Fin n) | t.card=3}
    (firstRoleCandidates F C) (univ : Finset η) (firstRoleCandidate C) top
  have hvalid (x : η×(Fin q→κ×Fin n)) (hx : x∈G) :=
    (mem_relativeGoodBin_iff id {t : Finset (Fin n) | t.card=3} (firstRoleCandidates F C)
      (univ : Finset η) (firstRoleCandidate C) top x).mp hx
  unfold lmSmallRelativeFamily lmSmallRelativeTests
  rw [relativeGridFamily_weight]
  split_ifs with ha
  · have hbudget : r+j+2=2*q+H := by
      have h := ha.2
      dsimp [r]; omega
    have h := sharp_smallBoundary_merged_bin_bound (q:=q) (j:=j) (H:=H) (r:=r) (a:=2) (n:=n)
      (id : Finset (Fin n)→Finset (Fin n)) {t | t.card=3}
      (fun t ht=>card_pos.mp (show 0<t.card from by change t.card=3 at ht; rw [ht]; decide))
      (firstRoleCandidates F C) (univ : Finset η) (firstRoleCandidate C) top G
      (by decide) hn hc hc1 hν hν' hbudget ha.1
      (by rw [card_univ,←Nat.card_eq_fintype_card]; exact hTop ha.1) hchild
      (fun x hx=>⟨(hvalid x hx).1,(hvalid x hx).2.1⟩)
      (fun x hx=>(hvalid x hx).2.2.1)
      (fun x hx=>(hvalid x hx).2.2.2.1)
      (fun x hx=>(hvalid x hx).2.2.2.2.1)
      (fun x hx=>(hvalid x hx).2.2.2.2.2.1)
      (fun x hx=>(hvalid x hx).2.2.2.2.2.2.1)
      (fun x hx=>(hvalid x hx).2.2.2.2.2.2.2)
    exact h
  · unfold smallBoundaryTerm
    split_ifs
    · unfold smallBoundaryWeight; positivity
    · exact le_rfl

theorem lmNearRelative_weight {n L R q H : ℕ} {κ : Type}
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n)))
    {ν ν' c E D δ B U : ℝ} (hn : 2≤n) (hc : 0<c) (hc1 : c≤1) (hν : 0<ν) (hν' : ν≤ν')
    (hTop : B*Real.log (n:ℝ)≤(q:ℝ) → (Nat.card (LMNearAlphabet L R δ (Real.log (n:ℝ)) q H):ℝ)≤
      ν^q*Real.exp (D*(Real.log ((q:ℝ)+2))^2+E*(H:ℝ)*U))
    (hchild : (∑ y∈firstRoleCandidates F C,(scaledParam 2 c n:ℝ)^(firstRoleCandidate C y).tests.card)≤(ν'/ν)*n) :
    ∑ x∈lmNearRelativeFamily L R δ B F C q H,
      (scaledParam 2 c n:ℝ)^(lmNearRelativeTests L R δ C x).card≤
      nearSurfaceTerm 2 (ν'*c^2) c E D δ B (Real.log (n:ℝ)) U q H := by
  letI (q H : ℕ) : Fintype (LMNearAlphabet L R δ (Real.log (n:ℝ)) q H) := Fintype.ofFinite _
  let r := nearSurfaceBudget 2 δ (Real.log (n:ℝ)) q+H
  let η := LMNearAlphabet L R δ (Real.log (n:ℝ)) q H
  let top := lmNearTopTests L R δ (Real.log (n:ℝ)) C q H
  let G := relativeGoodBin q r id {t : Finset (Fin n) | t.card=3}
    (firstRoleCandidates F C) (univ : Finset η) (firstRoleCandidate C) top
  have hvalid (x : η×(Fin q→κ×Fin n)) (hx : x∈G) :=
    (mem_relativeGoodBin_iff id {t : Finset (Fin n) | t.card=3} (firstRoleCandidates F C)
      (univ : Finset η) (firstRoleCandidate C) top x).mp hx
  unfold lmNearRelativeFamily lmNearRelativeTests
  rw [relativeGridFamily_weight]
  split_ifs with ha
  · have h := sharp_nearSurface_merged_bin_bound (q:=q) (H:=H) (a:=2) (n:=n)
      (id : Finset (Fin n)→Finset (Fin n)) {t | t.card=3}
      (fun t ht=>card_pos.mp (show 0<t.card from by change t.card=3 at ht; rw [ht]; decide))
      (firstRoleCandidates F C) (univ : Finset η) (firstRoleCandidate C) top G
      (by decide) hn hc hc1 hν hν' ha
      (by rw [card_univ,←Nat.card_eq_fintype_card]; exact hTop ha) hchild
      (fun x hx=>⟨(hvalid x hx).1,(hvalid x hx).2.1⟩)
      (fun x hx=>(hvalid x hx).2.2.1)
      (fun x hx=>(hvalid x hx).2.2.2.1)
      (fun x hx=>(hvalid x hx).2.2.2.2.1)
      (fun x hx=>(hvalid x hx).2.2.2.2.2.1)
      (fun x hx=>(hvalid x hx).2.2.2.2.2.2.1)
      (fun x hx=>(hvalid x hx).2.2.2.2.2.2.2)
    exact h
  · unfold nearSurfaceTerm
    rw [ite_eq_right ha]

end RandomThresholds
