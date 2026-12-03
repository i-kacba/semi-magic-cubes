import mysieve as S
S.run(181, 0, [400, 400, 400], extra=(479, 523, 757, 1439, 1801, 2251, 2591, 3907, 5113), inert_rule=False, log=lambda *a: print(*a, flush=True))
