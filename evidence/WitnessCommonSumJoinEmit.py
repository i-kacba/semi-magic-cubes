#!/usr/bin/env python3
"""Emit finite Lean rosters for the generated common-sum grouping."""

import json
from pathlib import Path

from witness_fixed_sum_cert import chain_text, pratt_chain


def saved(source, S, k, roots):
    extra = {"Boyer:published": 4315, "rank-two:R21": 4316, "R24:fresh": 4317,
             "R24:p193": 4318, "R24:r12": 4319}
    i = int(source.split(':')[1]) - 1 if source.startswith('archive:') else extra[source]
    return f"⟨{i}, {S}, {k}, ⟨{', '.join(map(str,roots))}⟩⟩"


def run():
    rows = json.loads(Path("WitnessCommonSumJoin.input.json").read_text())
    search = json.loads(Path("WitnessCommonSumJoin.search.jsonl").read_text().splitlines()[-1])
    assert len(rows) == 4318 and search["inputs"] == 4320 and search["multi"] == []
    primes = search["primes"]
    Path("WitnessCommonSumJoinPrimes.lean").write_text(
        "import WitnessCommonSumJoin\n\n"
        "/-! Separating primes for the R25 input manifest. -/\n\n"
        "namespace OMA.WitnessCommonSumJoin\n\n"
        "open OMA.WitnessFixedSum (prattChain prattChain_prime)\n\n"
        f"def primes : List ℕ := {primes}\n\n"
        "def characterPrimeChain : List (ℕ × ℕ × List (ℕ × ℕ)) :=\n"
        f"  {chain_text(pratt_chain(primes))}\n\n"
        "theorem characterPrimeChain_ok : prattChain [2] characterPrimeChain = true := by decide +kernel\n\n"
        "set_option maxHeartbeats 0 in\n"
        "set_option maxRecDepth 100000 in\n"
        "theorem primes_valid : ∀ p ∈ primes, primeOK p := by\n"
        "  have h : primes.all (fun p => decide (p%3=1 ∧ p<65536) &&\n"
        "    characterPrimeChain.any (fun c => c.1 == p)) = true := by decide +kernel\n"
        "  intro p hp\n"
        "  have h0 := List.all_eq_true.mp h p hp\n"
        "  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at h0\n"
        "  obtain ⟨c,hc,he⟩ := h0.2\n"
        "  have hprime := prattChain_prime (known := [2]) (by simp [Nat.prime_two]) characterPrimeChain_ok c hc\n"
        "  exact ⟨he ▸ hprime,h0.1.1,h0.1.2⟩\n\n"
        "end OMA.WitnessCommonSumJoin\n\n"
        "#print axioms OMA.WitnessCommonSumJoin.characterPrimeChain_ok\n"
        "#print axioms OMA.WitnessCommonSumJoin.primes_valid\n"
    )
    size = 550
    for i, start in enumerate(range(0,len(rows),size)):
        text = ["import WitnessCommonSumJoinPrimes","import WitnessCommonSumRematch","",
                "/-! One portion of the R25 archive manifest, preserving source row indices. -/","",
                "namespace OMA.WitnessCommonSumJoin",""]
        names = []
        block_size = 50
        end = min(start+size,len(rows))
        for j, k in enumerate(range(start,end,block_size)):
            name = f"groups{i}part{j}"
            names.append(name)
            text += ["set_option maxHeartbeats 0 in","set_option maxRecDepth 100000 in",
                     f"def {name} : List Group := ["]
            for d, group in rows[k:min(k+block_size,end)]:
                base, *copies = [saved(*r) for r in group]
                text.append(f"  ⟨{d}, {base}, [{', '.join(copies)}]⟩,")
            text += ["]","","set_option maxHeartbeats 0 in","set_option maxRecDepth 100000 in",
                     f"theorem {name}_checked : {name}.all (classCheck primes)=true := by decide +kernel",
                     "", "set_option maxHeartbeats 0 in","set_option maxRecDepth 100000 in",
                     f"theorem {name}_rematches : {name}.all (fun g => rematchesOK g.first)=true := by",
                     "  decide +kernel",""]
        text += [f"def groups{i} : List Group := "+" ++ ".join(names),"",
                 f"theorem groups{i}_checked : groups{i}.all (classCheck primes)=true := by",
                 f"  simp only [groups{i},List.all_append,Bool.and_self,",
                 "    "+", ".join(n+"_checked" for n in names)+"]","",
                 f"theorem groups{i}_rematches : groups{i}.all (fun g => rematchesOK g.first)=true := by",
                 f"  simp only [groups{i},List.all_append,Bool.and_self,",
                 "    "+", ".join(n+"_rematches" for n in names)+"]","",
                 "end OMA.WitnessCommonSumJoin","",
                 f"#print axioms OMA.WitnessCommonSumJoin.groups{i}_checked",
                 f"#print axioms OMA.WitnessCommonSumJoin.groups{i}_rematches"]
        Path(f"WitnessCommonSumJoinData{i}.lean").write_text("\n".join(text)+"\n")


if __name__ == "__main__":
    run()
