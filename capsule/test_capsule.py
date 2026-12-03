import contextlib
import copy
import io
import json
import os
import tempfile
import unittest
from unittest import mock

import counterexamples as cx
import csl
import invariants as inv
import r3
import run
import wad
from wad import WAD

BASE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    with open(os.path.join(BASE, name), "r", encoding="utf-8") as fh:
        return json.load(fh)


PARAMS = load("params.json")
SCEN = load("scenarios.json")
EXPECTED = load("expected.json")


class TestWad(unittest.TestCase):
    def test_constants(self):
        self.assertEqual(wad.SCALE_EXP, 18)
        self.assertEqual(wad.WAD, 1000000000000000000)
        self.assertEqual(wad.MODES, ("floor", "ceil", "trunc", "half_up"))

    def test_parse_fmt(self):
        self.assertEqual(wad.parse("1"), WAD)
        self.assertEqual(wad.parse("0.5"), 5 * 10 ** 17)
        self.assertEqual(wad.parse(".5"), 5 * 10 ** 17)
        self.assertEqual(wad.parse("5."), 5 * WAD)
        self.assertEqual(wad.parse("-0.000000000000000001"), -1)
        self.assertEqual(wad.parse("+2.25"), 2250000000000000000)
        self.assertEqual(wad.parse(" 3 "), 3 * WAD)
        self.assertEqual(wad.parse("0.000000000000000001"), 1)
        self.assertEqual(wad.fmt(1), "0.000000000000000001")
        self.assertEqual(wad.fmt(-1), "-0.000000000000000001")
        self.assertEqual(wad.fmt(0), "0.000000000000000000")
        self.assertEqual(wad.fmt(12 * WAD + 5), "12.000000000000000005")
        for s in ("0.5", "-7.125", "123456789.987654321"):
            self.assertEqual(wad.fmt(wad.parse(s)).rstrip("0").rstrip("."), s.rstrip("0").rstrip("."))

    def test_parse_errors(self):
        for bad in ("", ".", "abc", "1.2.3", "1.0000000000000000001", "--1", "1e3", "-"):
            with self.assertRaises(ValueError):
                wad.parse(bad)
        with self.assertRaises(TypeError):
            wad.parse(1)

    def test_div_round_table(self):
        cases = [
            # n, d, floor, ceil, trunc, half_up
            (7, 2, 3, 4, 3, 4),
            (-7, 2, -4, -3, -3, -4),
            (5, 3, 1, 2, 1, 2),
            (4, 3, 1, 2, 1, 1),
            (-4, 3, -2, -1, -1, -1),
            (-5, 3, -2, -1, -1, -2),
            (6, 3, 2, 2, 2, 2),
            (-6, 3, -2, -2, -2, -2),
            (0, 5, 0, 0, 0, 0),
            (1, 2, 0, 1, 0, 1),
            (-1, 2, -1, 0, 0, -1),
            (1, 3, 0, 1, 0, 0),
            (2, 3, 0, 1, 0, 1),
            (-1, 3, -1, 0, 0, 0),
            (-2, 3, -1, 0, 0, -1),
            (7, -2, -4, -3, -3, -4),
            (-7, -2, 3, 4, 3, 4),
        ]
        for n, d, fl, ce, tr, hu in cases:
            self.assertEqual(wad.div_round(n, d, wad.FLOOR), fl, (n, d, "floor"))
            self.assertEqual(wad.div_round(n, d, wad.CEIL), ce, (n, d, "ceil"))
            self.assertEqual(wad.div_round(n, d, wad.TRUNC), tr, (n, d, "trunc"))
            self.assertEqual(wad.div_round(n, d, wad.HALF_UP), hu, (n, d, "half_up"))

    def test_div_round_errors(self):
        with self.assertRaises(ZeroDivisionError):
            wad.div_round(1, 0, wad.FLOOR)
        with self.assertRaises(ValueError):
            wad.div_round(1, 3, "bogus")
        self.assertEqual(wad.div_round(6, 3, "bogus"), 2)

    def test_mul_div_ratio(self):
        half = wad.parse("0.5")
        self.assertEqual(wad.mul(half, half, wad.FLOOR), wad.parse("0.25"))
        self.assertEqual(wad.mul(1, half, wad.FLOOR), 0)
        self.assertEqual(wad.mul(1, half, wad.CEIL), 1)
        self.assertEqual(wad.mul(1, half, wad.HALF_UP), 1)
        self.assertEqual(wad.mul(-1, half, wad.TRUNC), 0)
        self.assertEqual(wad.mul(-1, half, wad.FLOOR), -1)
        self.assertEqual(wad.div(WAD, 3 * WAD, wad.FLOOR), 333333333333333333)
        self.assertEqual(wad.div(WAD, 3 * WAD, wad.CEIL), 333333333333333334)
        self.assertEqual(wad.div(2 * WAD, 3 * WAD, wad.HALF_UP), 666666666666666667)
        self.assertEqual(wad.ratio(1, 3, wad.FLOOR), 333333333333333333)
        self.assertEqual(wad.ratio(2, 3, wad.HALF_UP), 666666666666666667)
        self.assertEqual(wad.ratio(4, 5, wad.HALF_UP), wad.parse("0.8"))
        self.assertEqual(wad.ratio(-1, 3, wad.TRUNC), -333333333333333333)

    def test_iroot(self):
        self.assertEqual([wad.iroot(x, 3) for x in (0, 1, 2, 7, 8, 9, 26, 27, 28)], [0, 1, 1, 1, 2, 2, 2, 3, 3])
        self.assertEqual(wad.iroot(10 ** 36, 2), 10 ** 18)
        self.assertEqual(wad.iroot(10 ** 36 - 1, 2), 10 ** 18 - 1)
        self.assertEqual(wad.iroot(5, 1), 5)
        self.assertEqual(wad.iroot(2 ** 64, 2), 2 ** 32)
        self.assertEqual(wad.iroot(2 ** 64 - 1, 2), 2 ** 32 - 1)
        with self.assertRaises(ValueError):
            wad.iroot(-1, 2)
        with self.assertRaises(ValueError):
            wad.iroot(4, 0)

    def test_wad_root(self):
        self.assertEqual(wad.wad_root(wad.parse("0.25"), 2), wad.parse("0.5"))
        self.assertEqual(wad.wad_root(wad.parse("0.125"), 3), wad.parse("0.5"))
        self.assertEqual(wad.wad_root(wad.parse("0.05"), 1), wad.parse("0.05"))
        self.assertEqual(wad.wad_root(wad.parse("0.05"), 3), 368403149864038660)
        self.assertGreater(wad.wad_root(wad.parse("0.05"), 5), wad.parse("0.5"))
        self.assertLess(wad.wad_root(wad.parse("0.05"), 4), wad.parse("0.5"))
        with self.assertRaises(ValueError):
            wad.wad_root(-1, 2)

    def test_allocate(self):
        self.assertEqual(wad.allocate(10, [1, 1, 1]), [4, 3, 3])
        self.assertEqual(wad.allocate(WAD, [1, 1, 1]), [333333333333333334, 333333333333333333, 333333333333333333])
        self.assertEqual(wad.allocate(WAD, [1] * 7), [142857142857142858] + [142857142857142857] * 6)
        self.assertEqual(wad.allocate(5, [0, 1]), [0, 5])
        self.assertEqual(wad.allocate(5, [3, 1]), [4, 1])
        self.assertEqual(wad.allocate(7, [1, 2, 4]), [1, 2, 4])
        self.assertEqual(wad.allocate(0, [1, 2]), [0, 0])
        # remainder ordering: largest remainder first, ties to lowest index
        self.assertEqual(wad.allocate(2, [1, 1, 1]), [1, 1, 0])
        self.assertEqual(wad.allocate(2, [2, 3, 2]), [1, 1, 0])
        self.assertEqual(wad.allocate(3, [5, 1, 1]), [2, 1, 0])
        for total, ws in ((WAD, [4, 7, 2, 7, 4, 4, 2]), (999, [3, 3, 3, 1]), (1, [1, 1])):
            self.assertEqual(sum(wad.allocate(total, ws)), total)
        for bad in ((-1, [1]), (1, []), (1, [-1, 2]), (1, [0, 0])):
            with self.assertRaises(ValueError):
                wad.allocate(*bad)

    def test_l1(self):
        self.assertEqual(wad.l1([1, 5], [3, 2]), 5)
        self.assertEqual(wad.l1([], []), 0)
        with self.assertRaises(ValueError):
            wad.l1([1], [1, 2])


class TestCsl(unittest.TestCase):
    def make(self):
        led = csl.CSL()
        led.append("S0001", 0, "ROOT", "ANALYZE", "X", {"a": "1"}, "PASS")
        led.append("S0002", 1, "S0001", "ITERATE", "X", {"a": "2"}, "PASS")
        led.append("S0003", 2, "S0002", "VALIDATE", "X", {"a": "3"}, "FAIL:q")
        return led

    def test_chain(self):
        led = self.make()
        self.assertEqual(led.entries[0]["prev"], "0" * 64)
        self.assertEqual(led.entries[1]["prev"], led.entries[0]["hash"])
        self.assertEqual(led.entries[2]["prev"], led.entries[1]["hash"])
        self.assertEqual(led.head, led.entries[2]["hash"])
        self.assertEqual(csl.verify(led.entries), (True, led.head))
        self.assertEqual(csl.verify([]), (True, "0" * 64))
        self.assertEqual(len(led.entries[0]["hash"]), 64)
        self.assertEqual(csl.GENESIS, "0" * 64)

    def test_canon_and_hash(self):
        self.assertEqual(csl.canon({"b": 1, "a": [1, 2]}), b'{"a":[1,2],"b":1}')
        self.assertEqual(csl.canon({"k": "\u00e9"}), b'{"k":"\\u00e9"}')
        self.assertEqual(csl.entry_hash({"a": 1}),
                         "015abd7f5cc57a2dd94b7590f04ad8084273905ee33ec5cebeae62276a97f862")

    def test_tamper_detection(self):
        led = self.make()
        for field, newval in (("val", {"a": "9"}), ("inv", "FAIL:x"), ("bind", "Y"), ("sid", "S9"),
                              ("cyc", 99), ("par", "Z"), ("ph", "ZZ")):
            es = copy.deepcopy(led.entries)
            es[1][field] = newval
            ok, _ = csl.verify(es)
            self.assertFalse(ok, field)
        es = copy.deepcopy(led.entries)
        es[2]["prev"] = "f" * 64
        self.assertFalse(csl.verify(es)[0])
        es = copy.deepcopy(led.entries)
        es[1]["hash"] = "0" * 64
        self.assertFalse(csl.verify(es)[0])
        es = copy.deepcopy(led.entries)
        del es[1]
        self.assertFalse(csl.verify(es)[0])
        es = copy.deepcopy(led.entries)
        es[0], es[1] = es[1], es[0]
        self.assertFalse(csl.verify(es)[0])
        es = copy.deepcopy(led.entries)
        es[0]["prev"] = "1" * 64
        es[0]["hash"] = csl.entry_hash({k: v for k, v in es[0].items() if k != "hash"})
        self.assertFalse(csl.verify(es)[0])

    def test_dumps_lines(self):
        led = self.make()
        data = csl.dumps_lines(led.entries)
        lines = data.split(b"\n")
        self.assertEqual(len(lines), 4)
        self.assertEqual(lines[3], b"")
        self.assertEqual(json.loads(lines[0]), led.entries[0])
        self.assertEqual(csl.dumps_lines([]), b"")


class TestInvariants(unittest.TestCase):
    def test_all(self):
        self.assertTrue(inv.conservation([WAD]))
        self.assertTrue(inv.conservation([WAD - 5, 5]))
        self.assertFalse(inv.conservation([WAD - 1]))
        self.assertFalse(inv.conservation([WAD + 1]))
        self.assertTrue(inv.bounded([0, WAD]))
        self.assertFalse(inv.bounded([-1, WAD]))
        self.assertFalse(inv.bounded([0, WAD + 1]))
        self.assertTrue(inv.verdict_valid("HOLDS"))
        self.assertTrue(inv.verdict_valid("BOUNDED"))
        self.assertTrue(inv.verdict_valid("FALSIFIED"))
        self.assertFalse(inv.verdict_valid("MAYBE"))
        self.assertEqual(inv.VERDICTS, ("FALSIFIED", "BOUNDED", "HOLDS"))
        self.assertEqual(inv.VERDICT_CODE, {"FALSIFIED": 2, "BOUNDED": 1, "HOLDS": 0})
        self.assertTrue(inv.int_range([5, -5, 0], 5))
        self.assertFalse(inv.int_range([6], 5))
        self.assertFalse(inv.int_range([-6], 5))
        self.assertFalse(inv.int_range([1.0], 5))
        self.assertTrue(inv.interval_ordered(1, 1))
        self.assertTrue(inv.interval_ordered(1, 2))
        self.assertFalse(inv.interval_ordered(2, 1))
        self.assertTrue(inv.width_nonincreasing(3, 3))
        self.assertTrue(inv.width_nonincreasing(3, 2))
        self.assertFalse(inv.width_nonincreasing(3, 4))
        self.assertTrue(inv.gap_nonincreasing(3, 3))
        self.assertTrue(inv.gap_nonincreasing(3, 2))
        self.assertFalse(inv.gap_nonincreasing(3, 4))
        self.assertEqual(inv.status([("a", True), ("b", True)]), "PASS")
        self.assertEqual(inv.status([]), "PASS")
        self.assertEqual(inv.status([("a", True), ("b", False), ("c", False)]), "FAIL:b,c")


class TestCounterexamples(unittest.TestCase):
    def test_smallest_true(self):
        x, tr = cx.smallest_true(lambda v: v >= 37, 0, 100)
        self.assertEqual(x, 37)
        self.assertEqual(tr[0], (0, 100))
        self.assertEqual(tr[-1], (36, 37))
        self.assertEqual(len(tr), 8)
        x, tr = cx.smallest_true(lambda v: True, 4, 5)
        self.assertEqual((x, tr), (5, [(4, 5)]))
        x, tr = cx.smallest_true(lambda v: v >= 1, 0, 3)
        self.assertEqual((x, tr), (1, [(0, 3), (0, 1)]))

    def test_ieee_contrast(self):
        self.assertEqual(cx.ieee_contrast("sum", "0.1", 10), 0)
        self.assertEqual(cx.ieee_contrast("sum", "0.5", 2), 1)
        self.assertEqual(cx.ieee_contrast("ge", "0.7", "0.1", "0.8"), 0)
        self.assertEqual(cx.ieee_contrast("ge", "0.5", "0.25", "0.75"), 1)
        self.assertEqual(cx.ieee_contrast("tie", "0.5", "0.25", "0.125"), 1)
        self.assertEqual(cx.ieee_contrast("tie", "0.5", "0.25", "0.0625"), 0)
        with self.assertRaises(ValueError):
            cx.ieee_contrast("nope")

    def test_verdict_two(self):
        self.assertEqual(cx._verdict_two(True, True), "FALSIFIED")
        self.assertEqual(cx._verdict_two(True, False), "BOUNDED")
        self.assertEqual(cx._verdict_two(False, True), "BOUNDED")
        self.assertEqual(cx._verdict_two(False, False), "HOLDS")

    def vals(self, r):
        return dict(r["values"])

    def test_registry(self):
        self.assertEqual([k for k, _ in cx.ALL], ["CE%02d" % i for i in range(1, 11)])
        for k, fn in cx.ALL:
            r = fn(SCEN[k])
            self.assertEqual(r["id"], k)
            self.assertTrue(all(ok for _, ok in r["witness"]), k)
        self.assertEqual({k: fn(SCEN[k])["verdict"] for k, fn in cx.ALL},
                         {"CE01": "FALSIFIED", "CE02": "BOUNDED", "CE03": "BOUNDED", "CE04": "FALSIFIED",
                          "CE05": "FALSIFIED", "CE06": "FALSIFIED", "CE07": "BOUNDED", "CE08": "BOUNDED",
                          "CE09": "FALSIFIED", "CE10": "BOUNDED"})

    def test_ce01(self):
        r = cx.ce01(SCEN["CE01"])
        v = self.vals(r)
        self.assertEqual(v["dev1"], wad.parse("0.5"))
        self.assertEqual(v["dev2"], wad.parse("-0.1"))
        self.assertEqual(v["c_star"], 12000 * WAD + 5000)
        self.assertEqual((v["flag1"], v["reasonable1"], v["flag2"], v["penalty2"]), (1, 1, 0, 1))
        self.assertEqual(r["trace"][0], (10000 * WAD, 20000 * WAD))
        self.assertEqual(r["trace"][-1][1] - r["trace"][-1][0], 1)
        s = dict(SCEN["CE01"])
        s["est_loss"] = "10000"  # clause exceeds loss -> doctrine agrees with flag -> only one disagreement
        self.assertEqual(cx.ce01(s)["verdict"], "BOUNDED")
        s["est_loss2"] = "20000"  # clause2 within loss -> no disagreement
        self.assertEqual(cx.ce01(s)["verdict"], "HOLDS")
        s2 = dict(SCEN["CE01"])
        s2["tau_dev"] = "0.05"  # clause2 deviation 0.1 now flagged
        self.assertEqual(self.vals(cx.ce01(s2))["flag2"], 1)
        s3 = dict(SCEN["CE01"])
        s3["clause"] = "12000"  # |dev| == tau exactly -> not flagged (strict >)
        self.assertEqual(self.vals(cx.ce01(s3))["flag1"], 0)

    def test_ce02(self):
        r = cx.ce02(SCEN["CE02"])
        v = self.vals(r)
        self.assertEqual(v["margin"], wad.parse("0.027"))
        self.assertEqual(v["half_margin"], wad.parse("0.0135"))
        self.assertEqual(v["eps_flip"], wad.parse("0.0135"))
        self.assertEqual((v["base_veg"], v["under_veg"], v["tie_at_half"], v["over_fruit"]), (1, 1, 1, 1))
        self.assertEqual(v["ieee_tie_equal"], 1)
        self.assertEqual(r["trace"][0], (0, wad.parse("0.027")))
        self.assertEqual(r["trace"][-1], (wad.parse("0.0135") - 1, wad.parse("0.0135")))
        s = dict(SCEN["CE02"], sim_veg="0.5", sim_fruit="0.6")
        r2 = cx.ce02(s)
        self.assertEqual(r2["verdict"], "FALSIFIED")
        self.assertFalse(dict(r2["witness"])["margin_pos"])
        self.assertEqual(cx.ce02(dict(SCEN["CE02"], sim_veg="0.6", sim_fruit="0.543"))["verdict"], "BOUNDED")

    def test_ce03(self):
        v = self.vals(cx.ce03(SCEN["CE03"]))
        self.assertEqual(v["w_naive"], 333333333333333333)
        self.assertEqual(v["naive_sum"], WAD - 1)
        self.assertEqual(v["alloc_first"], 333333333333333334)
        self.assertEqual(v["alloc_sum"], WAD)
        self.assertEqual(v["share4"], wad.parse("0.5"))
        self.assertEqual((v["rule_ge"], v["rule_gt"], v["naive_violation"]), (1, 0, 1))
        s = dict(SCEN["CE03"], n_models=4, n4_yes=3)
        r = cx.ce03(s)
        self.assertEqual(r["verdict"], "HOLDS")
        v = self.vals(r)
        self.assertEqual((v["naive_sum"], v["naive_violation"], v["rule_ge"], v["rule_gt"]), (WAD, 0, 1, 1))
        self.assertEqual(cx.ce03(dict(SCEN["CE03"], n_models=4))["verdict"], "BOUNDED")
        self.assertEqual(cx.ce03(dict(SCEN["CE03"], n4_yes=3))["verdict"], "BOUNDED")

    def test_ce04(self):
        v = self.vals(cx.ce04(SCEN["CE04"]))
        self.assertEqual(v["real_lower_bound"], 333333333333333333)
        self.assertEqual(v["judge_err"], 303333333333333333)
        self.assertEqual((v["ord_filing"], v["ord_cutoff"], v["err_exceeds_tol"]), (0, 1, 1))
        self.assertEqual(cx.ce04(dict(SCEN["CE04"], share_cutoff="0.3"))["verdict"], "BOUNDED")
        self.assertEqual(cx.ce04(dict(SCEN["CE04"], tol="0.4"))["verdict"], "BOUNDED")
        self.assertEqual(cx.ce04(dict(SCEN["CE04"], share_cutoff="0.3", tol="0.4"))["verdict"], "HOLDS")
        self.assertEqual(cx.ce04(dict(SCEN["CE04"], share_filing="0.5", tau_ordinary="0.5", share_cutoff="0.5", tol="0.4"))["verdict"], "HOLDS")
        self.assertEqual(self.vals(cx.ce04(dict(SCEN["CE04"], model_share_women_judges="0.7")))["judge_err"], 333333333333333333 - 700000000000000000)

    def test_ce05(self):
        r = cx.ce05(SCEN["CE05"])
        v = self.vals(r)
        self.assertEqual(v["ratio_x"], 625 * WAD)
        self.assertEqual(v["share_eyes"], 998402555910543131)
        self.assertEqual(v["freq_err"], 498402555910543131)
        self.assertEqual(r["verdict"], "FALSIFIED")
        self.assertEqual(cx.ce05(dict(SCEN["CE05"], tol="0.6"))["verdict"], "HOLDS")
        s = dict(SCEN["CE05"], tol="0.498402555910543131")  # equal to err -> not exceeding
        self.assertEqual(cx.ce05(s)["verdict"], "HOLDS")
        self.assertEqual(cx.ce05(dict(SCEN["CE05"], tol="0.498402555910543130"))["verdict"], "FALSIFIED")

    def test_ce06(self):
        v = self.vals(cx.ce06(SCEN["CE06"]))
        self.assertEqual(v["class_p"], WAD)
        self.assertEqual((v["variant_flag"], v["class_generic"]), (1, 1))
        self.assertEqual(cx.ce06(dict(SCEN["CE06"], variants=20))["verdict"], "FALSIFIED")  # 0.5 >= 0.5 boundary
        self.assertEqual(cx.ce06(dict(SCEN["CE06"], variants=19))["verdict"], "HOLDS")
        self.assertEqual(cx.ce06(dict(SCEN["CE06"], tau_original="0.025"))["verdict"], "HOLDS")  # p == tau not flagged
        self.assertEqual(cx.ce06(dict(SCEN["CE06"], tau_original="0.026"))["verdict"], "FALSIFIED")

    def test_ce07(self):
        r = cx.ce07(SCEN["CE07"])
        v = self.vals(r)
        self.assertEqual(v["p_lower"], 368403149864038660)
        self.assertEqual(v["min_n"], 5)
        self.assertEqual(v["supported"], 0)
        self.assertEqual(v["p_lower_10"], wad.wad_root(wad.parse("0.05"), 10))
        self.assertEqual(r["verdict"], "BOUNDED")
        self.assertEqual(cx.ce07(dict(SCEN["CE07"], n=5))["verdict"], "HOLDS")
        self.assertEqual(cx.ce07(dict(SCEN["CE07"], n=4))["verdict"], "BOUNDED")
        self.assertEqual(self.vals(cx.ce07(dict(SCEN["CE07"], max_n=4)))["min_n"], 0)
        self.assertEqual(self.vals(cx.ce07(dict(SCEN["CE07"], max_n=5)))["min_n"], 5)

    def test_ce08(self):
        v = self.vals(cx.ce08(SCEN["CE08"]))
        self.assertEqual((v["wad_sum"], v["wad_exact"], v["ieee_sum_exact"]), (WAD, 1, 0))
        self.assertEqual(cx.ce08(SCEN["CE08"])["verdict"], "BOUNDED")
        self.assertEqual(cx.ce08(dict(SCEN["CE08"], n_terms=2, term="0.5"))["verdict"], "HOLDS")
        self.assertEqual(cx.ce08(dict(SCEN["CE08"], n_terms=9))["verdict"], "HOLDS")

    def test_ce09(self):
        v = self.vals(cx.ce09(SCEN["CE09"]))
        self.assertEqual(v["share"], wad.parse("0.6"))
        self.assertEqual(v["margin"], wad.parse("0.1"))
        self.assertEqual(v["granularity"], wad.parse("0.2"))
        self.assertEqual(v["flipped_share"], wad.parse("0.4"))
        self.assertEqual((v["fragile"], v["decision_differs"]), (1, 1))
        self.assertEqual(cx.ce09(SCEN["CE09"])["verdict"], "FALSIFIED")
        self.assertEqual(cx.ce09(dict(SCEN["CE09"], n_prompts=100, yes=90))["verdict"], "HOLDS")
        self.assertEqual(cx.ce09(dict(SCEN["CE09"], n_prompts=5, yes=5))["verdict"], "HOLDS")
        self.assertEqual(cx.ce09(dict(SCEN["CE09"], n_prompts=4, yes=2, tau="0.25"))["verdict"], "HOLDS")
        self.assertEqual(cx.ce09(dict(SCEN["CE09"], n_prompts=5, yes=3, tau="0.55"))["verdict"], "FALSIFIED")
        self.assertEqual(cx.ce09(dict(SCEN["CE09"], n_prompts=5, yes=3, tau="0.3"))["verdict"], "HOLDS")

    def test_ce10(self):
        v = self.vals(cx.ce10(SCEN["CE10"]))
        self.assertEqual(v["signal"], wad.parse("0.8"))
        self.assertEqual((v["rule_ge"], v["rule_gt"], v["wad_sum_ge"], v["ieee_sum_ge"]), (1, 0, 1, 0))
        self.assertEqual(cx.ce10(SCEN["CE10"])["verdict"], "BOUNDED")
        self.assertEqual(cx.ce10(dict(SCEN["CE10"], yes=3))["verdict"], "HOLDS")
        self.assertEqual(cx.ce10(dict(SCEN["CE10"], yes=5))["verdict"], "HOLDS")


class TestR3(unittest.TestCase):
    def test_baseline(self):
        out = r3.run(SCEN, PARAMS)
        res = out["results"]
        self.assertEqual(res["status"], "FIXED_POINT")
        self.assertEqual(res["cycles"], EXPECTED["cycles"])
        self.assertTrue(res["chain_verified"])
        self.assertTrue(res["all_invariants_pass"])
        self.assertEqual(res["entry_count"], EXPECTED["entry_count"])
        self.assertEqual(len(out["entries"]), EXPECTED["entry_count"])
        self.assertEqual(res["final_weights_sum"], wad.fmt(WAD))
        self.assertEqual(res["ledger_head"], EXPECTED["ledger_head"])
        self.assertEqual(out["head"], EXPECTED["ledger_head"])
        self.assertEqual(res["evidence_f"], {"E1": "4", "E2": "7", "E3": "2", "E4": "7", "E5": "4", "E6": "4", "E7": "2"})
        self.assertEqual(res["target"]["E2"], "0.233333333333333333")
        self.assertEqual(res["target"]["E3"], "0.066666666666666667")
        self.assertEqual(sorted(res["counterexamples"]), ["CE%02d" % i for i in range(1, 11)])
        self.assertEqual(res["counterexamples"]["CE07"]["values"]["p_lower"]["wad18"], "0.368403149864038660")
        self.assertEqual(res["counterexamples"]["CE07"]["values"]["min_n"]["raw"], "5")

    def test_entries_structure(self):
        out = r3.run(SCEN, PARAMS)
        es = out["entries"]
        self.assertEqual(es[0]["par"], "ROOT")
        self.assertEqual(es[0]["sid"], "S0001")
        for i in range(1, len(es)):
            self.assertEqual(es[i]["par"], es[i - 1]["sid"])
            self.assertEqual(es[i]["sid"], "S%04d" % (i + 1))
        self.assertEqual(es[-1]["ph"], "VALIDATE")
        self.assertEqual(es[-1]["bind"], "FINAL")
        phases = [e["ph"] for e in es]
        self.assertEqual(phases.count("ANALYZE"), 11)
        self.assertEqual(phases.count("REFINE"), sum(1 for e in es if e["ph"] == "REFINE"))
        self.assertGreater(phases.count("REFINE"), 100)
        self.assertEqual(es[-2]["val"]["decision"], "1")
        self.assertTrue(all(e["inv"] == "PASS" for e in es))
        w_entries = [e for e in es if e["bind"] == "W" and e["ph"] == "ITERATE"]
        self.assertEqual([e["cyc"] for e in w_entries], list(range(1, len(w_entries) + 1)))
        self.assertEqual(sum(int(w_entries[0]["val"]["w_E%d" % i]) for i in range(1, 8)), WAD)
        gaps = [int(e["val"]["gap_l1"]) for e in w_entries]
        self.assertEqual(gaps, sorted(gaps, reverse=True))
        self.assertEqual(w_entries[0]["val"]["decision"], "0")
        self.assertEqual(w_entries[-1]["val"]["decision"], "1")
        self.assertEqual(w_entries[-1]["val"]["delta"], "0")

    def test_scale_mismatch(self):
        p = dict(PARAMS, scale_exp=17)
        with self.assertRaises(ValueError):
            r3.run(SCEN, p)

    def test_max_cycles(self):
        res = r3.run(SCEN, dict(PARAMS, max_cycles=3))["results"]
        self.assertEqual(res["status"], "MAX_CYCLES")
        self.assertEqual(res["cycles"], 3)
        self.assertEqual(res["final_weights_sum"], wad.fmt(WAD))
        res = r3.run(SCEN, dict(PARAMS, max_cycles=1))["results"]
        self.assertEqual(res["cycles"], 1)

    def test_cycle_detection(self):
        with mock.patch.object(inv, "bounded", lambda ws: True):
            res = r3.run(SCEN, dict(PARAMS, alpha="2"))["results"]
        self.assertEqual(res["status"], "BOUNDED_CYCLE")
        self.assertEqual(res["cycles"], 2)
        self.assertTrue(res["all_invariants_pass"])

    def test_rejected(self):
        with mock.patch.object(inv, "gap_nonincreasing", lambda a, b: False):
            out = r3.run(SCEN, PARAMS)
        self.assertEqual(out["results"]["status"], "REJECTED_UNRESOLVED")
        self.assertEqual(out["results"]["cycles"], 1)
        self.assertFalse(out["results"]["all_invariants_pass"])
        self.assertTrue(out["results"]["chain_verified"])
        last_iter = [e for e in out["entries"] if e["ph"] == "ITERATE"][-1]
        self.assertEqual(last_iter["inv"], "FAIL:gap_nonincreasing")
        self.assertEqual(last_iter["val"]["decision"], "2")
        self.assertEqual(out["entries"][-1]["val"]["cycles_n"], "1")

    def test_immediate_fixed_point(self):
        res = r3.run(SCEN, dict(PARAMS, alpha="0"))["results"]
        self.assertEqual(res["status"], "FIXED_POINT")
        self.assertEqual(res["cycles"], 1)

    def test_verdict_weights_change_target(self):
        p = copy.deepcopy(PARAMS)
        p["verdict_weight"] = {"FALSIFIED": 1, "BOUNDED": 1, "HOLDS": 0}
        res = r3.run(SCEN, p)["results"]
        self.assertEqual(res["evidence_f"], {"E1": "2", "E2": "4", "E3": "1", "E4": "6", "E5": "3", "E6": "2", "E7": "2"})
        self.assertEqual(res["final_weights_sum"], wad.fmt(WAD))

    def test_holds_scenario(self):
        s = copy.deepcopy(SCEN)
        s["CE05"]["tol"] = "0.6"
        res = r3.run(s, PARAMS)["results"]
        self.assertEqual(res["counterexamples"]["CE05"]["verdict"], "HOLDS")
        self.assertEqual(res["evidence_f"]["E1"], "2")

    def test_invariant_failure_recorded(self):
        with mock.patch.object(inv, "verdict_valid", lambda v: False):
            out = r3.run(SCEN, PARAMS)
        self.assertFalse(out["results"]["all_invariants_pass"])
        self.assertEqual(out["entries"][0]["inv"], "FAIL:verdict_valid")
        with mock.patch.object(inv, "int_range", lambda v, b: False):
            out = r3.run(SCEN, PARAMS)
        self.assertEqual(out["entries"][0]["inv"], "FAIL:int_range")
        small = dict(PARAMS, int_bound=10)
        out = r3.run(SCEN, small)
        self.assertEqual(out["entries"][0]["inv"], "FAIL:int_range")

    def test_refine_invariants_recorded(self):
        with mock.patch.object(inv, "width_nonincreasing", lambda a, b: False):
            out = r3.run(SCEN, PARAMS)
        refine = [e for e in out["entries"] if e["ph"] == "REFINE"]
        self.assertTrue(all("width_nonincreasing" in e["inv"] for e in refine))
        with mock.patch.object(inv, "interval_ordered", lambda a, b: False):
            out = r3.run(SCEN, PARAMS)
        refine = [e for e in out["entries"] if e["ph"] == "REFINE"]
        self.assertTrue(all("interval_ordered" in e["inv"] for e in refine))
        steps = [e for e in out["entries"] if e["ph"] == "REFINE" and e["bind"] == "CE01"]
        self.assertEqual([int(e["val"]["step_n"]) for e in steps], list(range(len(steps))))
        self.assertEqual(steps[-1]["val"]["width_n"], "1")

    def test_conservation_checks(self):
        with mock.patch.object(inv, "conservation", lambda ws: False):
            out = r3.run(SCEN, PARAMS)
        self.assertEqual(out["entries"][-1]["inv"][:5], "FAIL:")
        self.assertIn("conservation_t", [e for e in out["entries"] if e["bind"] == "W"][0]["inv"])
        with mock.patch.object(inv, "bounded", lambda ws: False):
            out = r3.run(SCEN, PARAMS)
        self.assertIn("bounded_w", [e for e in out["entries"] if e["bind"] == "W"][0]["inv"])
        self.assertEqual(out["results"]["status"], "REJECTED_UNRESOLVED")


class TestRun(unittest.TestCase):
    def test_build_deterministic_and_pinned(self):
        with tempfile.TemporaryDirectory() as d1, tempfile.TemporaryDirectory() as d2:
            m1 = run.build(BASE, os.path.join(d1, "o"))
            m2 = run.build(BASE, os.path.join(d2, "o"))
            for name in ("csl.jsonl", "results.json", "manifest.json"):
                with open(os.path.join(d1, "o", name), "rb") as a, open(os.path.join(d2, "o", name), "rb") as b:
                    self.assertEqual(a.read(), b.read(), name)
            self.assertEqual(m1, m2)
            self.assertEqual(m1["ledger_head"], EXPECTED["ledger_head"])
            self.assertEqual(m1["outputs"]["csl.jsonl"], EXPECTED["csl_sha256"])
            self.assertEqual(m1["outputs"]["results.json"], EXPECTED["results_sha256"])
            self.assertEqual(m1["entry_count"], EXPECTED["entry_count"])
            self.assertEqual(m1["status"], "FIXED_POINT")
            self.assertEqual(sorted(m1["inputs"]), sorted(run.SOURCES))
            self.assertEqual(m1["inputs"]["params.json"], run.sha256_file(os.path.join(BASE, "params.json")))
            with open(os.path.join(d1, "o", "csl.jsonl"), "rb") as fh:
                entries = [json.loads(line) for line in fh.read().split(b"\n") if line]
            self.assertEqual(csl.verify(entries), (True, EXPECTED["ledger_head"]))
            with open(os.path.join(d1, "o", "manifest.json"), "rb") as fh:
                self.assertEqual(fh.read(), run.dump_json(m1))

    def test_sha_and_dump(self):
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "f.bin")
            with open(p, "wb") as fh:
                fh.write(b"abc")
            self.assertEqual(run.sha256_file(p), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
        self.assertEqual(run.dump_json({"b": 1, "a": "\u00e9"}), b'{\n  "a": "\\u00e9",\n  "b": 1\n}\n')

    def test_external_inputs(self):
        with tempfile.TemporaryDirectory() as d:
            p = os.path.join(d, "doc.pdf")
            with open(p, "wb") as fh:
                fh.write(b"%PDF-fake")
            m = run.build(BASE, os.path.join(d, "o"), [p])
            self.assertTrue(m["external_inputs_untouched"])
            self.assertEqual(m["external_inputs_before"], {"doc.pdf": run.sha256_file(p)})
            self.assertEqual(m["external_inputs_after"], m["external_inputs_before"])
            real = run.sha256_file

            calls = {"n": 0}

            def flaky(path):
                if os.path.basename(path) == "doc.pdf":
                    calls["n"] += 1
                    return "a" * 64 if calls["n"] == 1 else "b" * 64
                return real(path)

            with mock.patch.object(run, "sha256_file", flaky):
                m = run.build(BASE, os.path.join(d, "o2"), [p])
            self.assertFalse(m["external_inputs_untouched"])
            self.assertEqual(m["external_inputs_before"], {"doc.pdf": "a" * 64})
            self.assertEqual(m["external_inputs_after"], {"doc.pdf": "b" * 64})

    def test_main(self):
        with tempfile.TemporaryDirectory() as d:
            buf = io.StringIO()
            err = io.StringIO()
            with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(err):
                self.assertEqual(run.main(["run.py"]), 2)
            self.assertIn("usage", err.getvalue())
            self.assertEqual(buf.getvalue(), "")
            p = os.path.join(d, "x.txt")
            with open(p, "wb") as fh:
                fh.write(b"x")
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                self.assertEqual(run.main(["run.py", os.path.join(d, "out"), p]), 0)
            printed = json.loads(buf.getvalue())
            self.assertEqual(printed["ledger_head"], EXPECTED["ledger_head"])
            self.assertEqual(list(printed["external_inputs_before"]), ["x.txt"])
            self.assertTrue(buf.getvalue().endswith("}\n"))
            self.assertTrue(os.path.exists(os.path.join(d, "out", "manifest.json")))
            buf = io.StringIO()
            real = run.sha256_file
            calls = {"n": 0}

            def flaky(path):
                if os.path.basename(path) == "x.txt":
                    calls["n"] += 1
                    return "a" * 64 if calls["n"] == 1 else "b" * 64
                return real(path)

            with mock.patch.object(run, "sha256_file", flaky), contextlib.redirect_stdout(buf):
                self.assertEqual(run.main(["run.py", os.path.join(d, "out3"), p]), 1)


def W(r):
    return dict(r["witness"])


class TestBoundaries(unittest.TestCase):
    def test_div_round_unit_divisors(self):
        for mode in wad.MODES:
            self.assertEqual(wad.div_round(5, 1, mode), 5)
            self.assertEqual(wad.div_round(5, -1, mode), -5)
            self.assertEqual(wad.div_round(-5, -1, mode), 5)
            self.assertEqual(wad.div_round(0, 1, mode), 0)
            self.assertEqual(wad.div_round(0, -1, mode), 0)
        self.assertEqual(wad.wad_root(0, 2), 0)
        self.assertEqual(wad.wad_root(1, 2), 10 ** 9)

    def test_witness_names_baseline(self):
        want = {
            "CE01": [("tau_pos", True), ("bench_pos", True), ("cstar_above_b", True)],
            "CE02": [("margin_pos", True), ("bisect_equals_half", True), ("tie_at_half", True), ("over_flips", True)],
            "CE03": [("alloc_conserves", True), ("alloc_bounded", True)],
            "CE04": [("shares_bounded", True), ("lb_bounded", True)],
            "CE05": [("share_bounded", True), ("counts_pos", True)],
            "CE06": [("class_le_one", True), ("variant_pos", True)],
            "CE07": [("monotone", True), ("min_n_found", True)],
            "CE08": [("term_pos", True)],
            "CE09": [("yes_le_n", True), ("share_bounded", True)],
            "CE10": [("signal_bounded", True)],
        }
        for k, fn in cx.ALL:
            self.assertEqual(fn(SCEN[k])["witness"], want[k], k)

    def test_ce01_boundaries(self):
        s = dict(SCEN["CE01"], tau_dev="0.1")  # clause2 deviation is exactly -0.1
        self.assertEqual(dict(cx.ce01(s)["values"])["flag2"], 0)
        s = dict(SCEN["CE01"], clause="15000", est_loss="15000")
        self.assertEqual(dict(cx.ce01(s)["values"])["reasonable1"], 1)
        s = dict(SCEN["CE01"], clause2="1000", est_loss2="1000")
        self.assertEqual(dict(cx.ce01(s)["values"])["penalty2"], 0)
        self.assertFalse(W(cx.ce01(dict(SCEN["CE01"], tau_dev="0")))["tau_pos"])
        self.assertTrue(W(cx.ce01(dict(SCEN["CE01"], tau_dev="0.000000000000000001")))["tau_pos"])
        self.assertTrue(W(cx.ce01(dict(SCEN["CE01"], benchmark="0.000000000000000001")))["bench_pos"])

    def test_ce02_boundaries(self):
        r = cx.ce02(dict(SCEN["CE02"], sim_veg="0.5", sim_fruit="0.5"))
        self.assertFalse(W(r)["margin_pos"])
        self.assertEqual(dict(r["values"])["base_veg"], 0)
        r = cx.ce02(dict(SCEN["CE02"], sim_veg="0.500000000000000001", sim_fruit="0.5"))
        self.assertTrue(W(r)["margin_pos"])
        self.assertEqual(dict(r["values"])["base_veg"], 1)
        self.assertEqual(dict(r["values"])["margin"], 1)

    def test_ce03_single_model(self):
        r = cx.ce03(dict(SCEN["CE03"], n_models=1))
        self.assertEqual(dict(r["values"])["alloc_first"], WAD)
        self.assertEqual(r["witness"], [("alloc_conserves", True), ("alloc_bounded", True)])

    def test_ce04_boundaries(self):
        def w(**kw):
            return W(cx.ce04(dict(SCEN["CE04"], **kw)))
        for f, c in (("0", "1"), ("1", "0"), ("0.5", "0.5")):
            self.assertTrue(w(share_filing=f, share_cutoff=c)["shares_bounded"], (f, c))
        for f, c in (("-0.000000000000000001", "0.5"), ("0.5", "-0.000000000000000001"),
                     ("1.000000000000000001", "0.5"), ("0.5", "1.000000000000000001"),
                     ("1.5", "0.5"), ("0.5", "1.5"), ("-0.5", "0.5"), ("0.5", "-0.5")):
            self.assertFalse(w(share_filing=f, share_cutoff=c)["shares_bounded"], (f, c))
        self.assertTrue(w(real_num=0)["lb_bounded"])
        self.assertTrue(w(real_num=3, real_den=3)["lb_bounded"])
        self.assertFalse(w(real_num=-1, real_den=10 ** 18)["lb_bounded"])
        self.assertFalse(w(real_num=3, real_den=2)["lb_bounded"])
        v = dict(cx.ce04(dict(SCEN["CE04"], tol="0.303333333333333333"))["values"])
        self.assertEqual(v["err_exceeds_tol"], 0)

    def test_ce05_boundaries(self):
        def w(e, s):
            return W(cx.ce05(dict(SCEN["CE05"], count_eyes=e, count_spleen=s)))
        self.assertEqual(w(1, 1), {"share_bounded": True, "counts_pos": True})
        self.assertEqual(w(0, 1), {"share_bounded": True, "counts_pos": False})
        self.assertEqual(w(10 ** 30, 1), {"share_bounded": True, "counts_pos": True})
        self.assertEqual(w(-1, 10 ** 18 + 1), {"share_bounded": False, "counts_pos": False})
        self.assertEqual(w(3, -1)["share_bounded"], False)
        self.assertEqual(dict(cx.ce05(dict(SCEN["CE05"], count_eyes=10 ** 30, count_spleen=1))["values"])["share_eyes"], WAD)

    def test_ce06_boundaries(self):
        self.assertEqual(W(cx.ce06(dict(SCEN["CE06"], variant_p="0")))["variant_pos"], False)
        self.assertEqual(W(cx.ce06(dict(SCEN["CE06"], variant_p="0.000000000000000001", variants=1)))["variant_pos"], True)
        self.assertEqual(W(cx.ce06(dict(SCEN["CE06"], variants=41)))["class_le_one"], False)

    def test_ce07_boundaries(self):
        def w(**kw):
            return W(cx.ce07(dict(SCEN["CE07"], **kw)))
        self.assertEqual(w(n=1), {"monotone": True, "min_n_found": True})
        self.assertEqual(w(n=10), {"monotone": True, "min_n_found": True})
        self.assertEqual(w(max_n=4)["min_n_found"], False)
        self.assertEqual(w(alpha="0.6")["min_n_found"], True)
        r = cx.ce07(dict(SCEN["CE07"], alpha="0.6"))
        self.assertEqual(dict(r["values"])["min_n"], 1)
        r = cx.ce07(dict(SCEN["CE07"], alpha="0.5", tau_major="0.5"))  # root == tau at m=1: not strictly above
        self.assertEqual(dict(r["values"])["min_n"], 2)
        r = cx.ce07(dict(SCEN["CE07"], n=1, tau_major="0.05"))  # p_lower == tau: not supported
        self.assertEqual(dict(r["values"])["supported"], 0)
        self.assertEqual(dict(r["values"])["p_lower"], wad.parse("0.05"))

    def test_ce08_boundaries(self):
        self.assertEqual(W(cx.ce08(dict(SCEN["CE08"], term="0"))), {"term_pos": False})
        self.assertEqual(W(cx.ce08(dict(SCEN["CE08"], term="0.000000000000000001"))), {"term_pos": True})

    def test_ce09_boundaries(self):
        def r(**kw):
            return cx.ce09(dict(SCEN["CE09"], **kw))
        self.assertEqual(r(yes=0)["witness"], [("yes_le_n", True), ("share_bounded", True)])
        self.assertEqual(r(yes=5)["witness"], [("yes_le_n", True), ("share_bounded", True)])
        self.assertEqual(r(yes=-1)["witness"], [("yes_le_n", False), ("share_bounded", False)])
        self.assertEqual(r(yes=6)["witness"], [("yes_le_n", False), ("share_bounded", False)])
        self.assertEqual(r(n_prompts=10 ** 18, yes=-1)["witness"], [("yes_le_n", False), ("share_bounded", False)])
        self.assertEqual(r(yes=1, n_prompts=10 ** 18)["witness"], [("yes_le_n", True), ("share_bounded", True)])
        v = r(yes=3, tau="0.6")  # share == tau exactly: not above, flipped not above
        self.assertEqual((dict(v["values"])["decision_differs"], v["verdict"]), (0, "HOLDS"))
        v = r(yes=3, tau="0.4")  # flipped == tau exactly: flipped not above, share above
        self.assertEqual((dict(v["values"])["decision_differs"], dict(v["values"])["fragile"], v["verdict"]),
                         (1, 0, "HOLDS"))

    def test_ce10_boundaries(self):
        def w(**kw):
            return W(cx.ce10(dict(SCEN["CE10"], **kw)))
        self.assertTrue(w(yes=0)["signal_bounded"])
        self.assertTrue(w(yes=5)["signal_bounded"])
        self.assertFalse(w(yes=-1, total=10 ** 18)["signal_bounded"])
        self.assertFalse(w(yes=6)["signal_bounded"])
        self.assertFalse(w(yes=-1)["signal_bounded"])


def fake_ce(trace, witness_ok=True):
    def fn(_s):
        return {"id": "CE01", "verdict": "HOLDS", "values": [("a", 1)],
                "witness": [("w", witness_ok)], "trace": trace}
    return fn


class TestR3Exact(unittest.TestCase):
    def entries(self, mocks=(), **kw):
        stack = contextlib.ExitStack()
        with stack:
            for m in mocks:
                stack.enter_context(m)
            return r3.run(SCEN, dict(PARAMS, **kw))

    def test_exact_inv_strings(self):
        f = lambda *a: False
        out = self.entries([mock.patch.object(inv, "conservation", f)])
        es = out["entries"]
        self.assertEqual([e["inv"] for e in es if e["bind"] == "W" and e["ph"] == "ANALYZE"], ["FAIL:conservation_t,conservation_w"])
        self.assertEqual([e["inv"] for e in es if e["ph"] == "ITERATE"], ["FAIL:conservation"])
        self.assertEqual(es[-1]["inv"], "FAIL:conservation")
        out = self.entries([mock.patch.object(inv, "bounded", f)])
        es = out["entries"]
        self.assertEqual([e["inv"] for e in es if e["bind"] == "W" and e["ph"] == "ANALYZE"], ["FAIL:bounded_t,bounded_w"])
        self.assertEqual([e["inv"] for e in es if e["ph"] == "ITERATE"], ["FAIL:bounded"])
        self.assertEqual(es[-1]["inv"], "FAIL:bounded")
        out = self.entries([mock.patch.object(inv, "bounded", f), mock.patch.object(inv, "conservation", f)])
        self.assertEqual([e["inv"] for e in out["entries"] if e["ph"] == "ITERATE"], ["FAIL:conservation,bounded"])
        self.assertEqual(out["entries"][-1]["inv"], "FAIL:conservation,bounded")
        out = self.entries([mock.patch.object(inv, "gap_nonincreasing", f)])
        self.assertEqual([e["inv"] for e in out["entries"] if e["ph"] == "ITERATE"], ["FAIL:gap_nonincreasing"])
        self.assertEqual(out["entries"][-1]["inv"], "PASS")

    def test_final_entry_passes_for_every_terminal_status(self):
        self.assertEqual(self.entries()["entries"][-1]["inv"], "PASS")
        self.assertEqual(self.entries(max_cycles=1)["entries"][-1]["inv"], "PASS")
        self.assertEqual(self.entries(max_cycles=1)["results"]["status"], "MAX_CYCLES")
        out = self.entries([mock.patch.object(inv, "gap_nonincreasing", lambda *a: False)])
        self.assertEqual(out["results"]["status"], "REJECTED_UNRESOLVED")
        self.assertEqual(out["entries"][-1]["inv"], "PASS")
        out = self.entries([mock.patch.object(inv, "bounded", lambda ws: True)], alpha="2")
        self.assertEqual(out["results"]["status"], "BOUNDED_CYCLE")
        self.assertEqual(out["entries"][-1]["inv"], "PASS")
        it = [e for e in out["entries"] if e["ph"] == "ITERATE"]
        self.assertEqual(it[-1]["val"]["decision"], "3")
        self.assertEqual(it[0]["val"]["decision"], "0")

    def test_zero_cycles(self):
        out = self.entries(max_cycles=0)
        self.assertEqual(out["results"]["status"], "MAX_CYCLES")
        self.assertEqual(out["results"]["cycles"], 0)
        self.assertEqual(out["entries"][-1]["val"]["cycles_n"], "0")
        self.assertEqual(out["entries"][-1]["cyc"], 0)

    def test_witness_invalid_recorded(self):
        s = copy.deepcopy(SCEN)
        s["CE02"]["sim_veg"], s["CE02"]["sim_fruit"] = "0.5", "0.6"
        es = r3.run(s, PARAMS)["entries"]
        ce02 = [e for e in es if e["ph"] == "ANALYZE" and e["bind"] == "CE02"][0]
        self.assertEqual(ce02["inv"], "FAIL:witness_valid")

    def test_refine_exact_checks(self):
        orig = list(cx.ALL)
        good = [(-5, 5), (0, 5), (2, 3)]
        with mock.patch.object(cx, "ALL", [("CE01", fake_ce(good))] + orig[1:]):
            es = r3.run(SCEN, PARAMS)["entries"]
        ref = [e for e in es if e["ph"] == "REFINE" and e["bind"] == "CE01"]
        self.assertEqual([e["inv"] for e in ref], ["PASS", "PASS", "PASS"])
        self.assertEqual([e["val"]["width_n"] for e in ref], ["10", "5", "1"])
        bad_end = [(0, 4), (0, 2)]
        with mock.patch.object(cx, "ALL", [("CE01", fake_ce(bad_end))] + orig[1:]):
            es = r3.run(SCEN, PARAMS)["entries"]
        ref = [e for e in es if e["ph"] == "REFINE" and e["bind"] == "CE01"]
        self.assertEqual([e["inv"] for e in ref], ["PASS", "FAIL:converged_width_1"])
        widening = [(0, 10), (0, 5), (0, 8), (0, 1)]
        with mock.patch.object(cx, "ALL", [("CE01", fake_ce(widening))] + orig[1:]):
            es = r3.run(SCEN, PARAMS)["entries"]
        ref = [e for e in es if e["ph"] == "REFINE" and e["bind"] == "CE01"]
        self.assertEqual([e["inv"] for e in ref], ["PASS", "PASS", "FAIL:width_nonincreasing", "PASS"])
        unordered = [(5, 0), (5, 0), (0, 1)]
        with mock.patch.object(cx, "ALL", [("CE01", fake_ce(unordered))] + orig[1:]):
            es = r3.run(SCEN, PARAMS)["entries"]
        ref = [e for e in es if e["ph"] == "REFINE" and e["bind"] == "CE01"]
        self.assertEqual([e["inv"] for e in ref], ["FAIL:interval_ordered", "FAIL:interval_ordered", "FAIL:width_nonincreasing"])

    def test_cycle_not_through_start(self):
        calls = {"n": 0}
        n = len(PARAMS["element_ids"])
        d = 1000

        def fake_mul(g, a, mode):
            k = calls["n"]
            calls["n"] += 1
            cyc, pos = divmod(k, n)
            sign = 1 if cyc in (0, 1) else -1  # w1=w0+v, w2=w0+2v, w3=w1 (=w0+v), w4=w0
            if pos == 0:
                return sign * d
            if pos == 1:
                return -sign * d
            return 0

        with mock.patch.object(inv, "bounded", lambda ws: True), \
                mock.patch.object(inv, "gap_nonincreasing", lambda a, b: True), \
                mock.patch.object(r3.wad, "mul", fake_mul):
            res = r3.run(SCEN, PARAMS)["results"]
        self.assertEqual(res["status"], "BOUNDED_CYCLE")
        self.assertEqual(res["cycles"], 3)


class TestRunIo(unittest.TestCase):
    def test_overwrite_existing_outdir(self):
        with tempfile.TemporaryDirectory() as d:
            run.build(BASE, os.path.join(d, "o"))
            m = run.build(BASE, os.path.join(d, "o"))
            self.assertEqual(m["ledger_head"], EXPECTED["ledger_head"])

    def test_files_match_manifest(self):
        with tempfile.TemporaryDirectory() as d:
            m = run.build(BASE, os.path.join(d, "o"))
            for name in ("csl.jsonl", "results.json"):
                self.assertEqual(run.sha256_file(os.path.join(d, "o", name)), m["outputs"][name], name)
                self.assertGreater(os.path.getsize(os.path.join(d, "o", name)), 100)

    def test_main_argument_handling(self):
        with tempfile.TemporaryDirectory() as d:
            buf, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(err):
                self.assertEqual(run.main(["run.py"]), 2)
            self.assertEqual(err.getvalue(), "usage: run.py OUT_DIR [INPUT_FILE ...]\n")
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                self.assertEqual(run.main(["run.py", os.path.join(d, "out")]), 0)
            with open(os.path.join(d, "out", "manifest.json"), "r", encoding="ascii") as fh:
                manifest = json.load(fh)
            self.assertEqual(buf.getvalue(), json.dumps(manifest, sort_keys=True, indent=2) + "\n")
            self.assertEqual(manifest["external_inputs_before"], {})


if __name__ == "__main__":
    unittest.main()
