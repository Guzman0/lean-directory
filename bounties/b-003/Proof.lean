import LeanBunker.Model.Trace

theorem LeanBunker.Model.execute_backed_by_current_signatures {T : Sorts} (o : Oracle T)
    (s s' : State T) (action : T.Bytes) (ctx : T.Ctx) (hr : Reachable o s)
    (h : step o s (.execute action ctx) = .ok s') :
    ∃ S : List Slot, S.Nodup ∧ s.threshold ≤ S.length ∧
      ∀ i ∈ S, s.present i = true ∧ i.val < s.keyCount ∧
        ∃ σ : T.Sig, o.valid (s.keys i) s.nonce (o.sha action) σ = .ok true := by
  -- Invariant: every set approval bit belongs to a present slot below key_count whose key
  -- has a signature the oracle accepts over the pending hash at the current nonce.
  let P : State T → Prop := fun t => ∀ i : Slot, t.approvals i = true →
    t.present i = true ∧ i.val < t.keyCount ∧
      ∃ σ : T.Sig, o.valid (t.keys i) t.nonce t.pendingHash σ = .ok true
  have hP : ∀ (t t' : State T) (x : Instr T), P t → step o t x = .ok t' → P t' := by
    intro t t' x ht hx
    cases x with
    | addKey c sg idx raw =>
      obtain ⟨-, -, -, hi, k, -, hpf, -, rfl⟩ := step_addKey_ok hx
      intro j hj
      obtain ⟨hpj, hkj, σ, hσ⟩ := ht j hj
      have hne : j ≠ ⟨idx, hi⟩ := by
        intro he
        rw [he, hpf] at hpj
        cases hpj
      refine ⟨?_, hkj, σ, ?_⟩
      · simp [setBit, hpj]
      · simpa [setKey, hne] using hσ
    | finalize c sg =>
      obtain ⟨-, -, -, -, -, rfl⟩ := step_finalize_ok hx
      exact ht
    | propose hash idx σ =>
      obtain ⟨-, hi, hk, hp, hv, hcase⟩ := step_propose_ok hx
      rcases hcase with ⟨-, hph, -, rfl⟩ | ⟨-, rfl⟩
      · intro j hj
        by_cases hji : j = ⟨idx, hi⟩
        · subst hji
          exact ⟨hp, hk, σ, by simpa [hph] using hv⟩
        · have hj' : t.approvals j = true := by simpa [setBit, hji] using hj
          exact ht j hj'
      · intro j hj
        have hji : j = ⟨idx, hi⟩ := by simpa [onlyBit] using hj
        subst hji
        exact ⟨hp, hk, σ, hv⟩
    | approve idx σ =>
      obtain ⟨-, -, hi, hk, hp, -, hv, rfl⟩ := step_approve_ok hx
      intro j hj
      by_cases hji : j = ⟨idx, hi⟩
      · subst hji
        exact ⟨hp, hk, σ, hv⟩
      · have hj' : t.approvals j = true := by simpa [setBit, hji] using hj
        exact ht j hj'
    | execute b c =>
      obtain ⟨-, -, -, -, -, hra⟩ := step_execute_ok hx
      obtain ⟨ks, th, -, rfl⟩ := runAction_ok hra
      intro j hj
      simp [noBits] at hj
    | executeWithSigs es b c =>
      obtain ⟨-, -, -, -, -, hra⟩ := step_executeWithSigs_ok hx
      obtain ⟨ks, th, -, rfl⟩ := runAction_ok hra
      intro j hj
      simp [noBits] at hj
  have hPs : P s := by
    obtain ⟨a, th, n, zk, zh, s0, tr, hi, rfl⟩ := hr
    refine runs_preserves P o hP tr s0 ?_
    unfold init at hi
    split at hi
    · cases hi
      intro j hj
      simp [noBits] at hj
    · cases hi
  obtain ⟨-, -, hh, q, hnd, hlen, hq⟩ := I1_execute_needs_quorum o s s' action ctx h
  refine ⟨q, hnd, hlen, fun i hi => ?_⟩
  obtain ⟨ha, hp, hk⟩ := hq i hi
  obtain ⟨-, -, σ, hσ⟩ := hPs i ha
  exact ⟨hp, hk, σ, by rw [hh]; exact hσ⟩
