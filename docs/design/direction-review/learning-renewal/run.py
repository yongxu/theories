"""Replay the two positions. Every row is computed by world.tick."""
import argparse
from world import Conditions, start, tick

MODES = {
    "blind": dict(guide=False),
    "reuse": {},
    "sealed": dict(link=True, consult=False),
    "learn": dict(link=True),
    "guard": dict(link=True, guard=True),
}
STATUS = {"rebuilt": "交接", "empty": "无钱再试", "dry": "取用点已空",
          "unpaid": "付不起重建", "no material": "没有材料", "miss": "新输入失手"}


def main():
    parser = argparse.ArgumentParser(description="从同一条整数线实际取用，重建下一位学习者")
    parser.add_argument("--mode", choices=MODES, default="guard")
    parser.add_argument("--balance", type=int, default=96)
    parser.add_argument("--income", type=int, default=26)
    parser.add_argument("--cap", type=int, help="每次交接能携带的余额上限，不限起动金")
    parser.add_argument("--rounds", type=int, default=22)
    parser.add_argument("--detail", type=int, help="展开第几次接触的每一笔读数")
    parser.add_argument("--drift", action="store_true", help="每次实取都改变连续输入")
    parser.add_argument("--both", action="store_true", help="两端各有一副起动装置")
    parser.add_argument("--cut", choices=("income", "material"), help="切断回款或重建材料")
    args = parser.parse_args()
    if min(args.income, args.balance, args.rounds, args.cap or 0) < 0:
        parser.error("余额、回款与轮数须非负")
    law = Conditions(args.income, route=args.cut != "income",
                     material=args.cut != "material", capacity=args.cap, **MODES[args.mode])
    s = start(args.balance, args.both, args.drift)
    print("轮次  端  初储  用去  实收  交接费  留给下一位    交给下一位的查找范围")
    for k in range(1, args.rounds + 1):
        t, events = tick(s, law)
        for e in events:
            a, old, new = e.attempt, s.kits[e.side], t.kits[1 - e.side]
            result = str(new.balance) if new else STATUS[e.status]
            regions = str(new.regions) if new and new.regions else "—"
            print(f"{k:>3}   {'右' if e.side else '左'}  {old.balance:>4}  {len(a.log):>4}"
                  f"  {e.received:>4}   {e.rebuilt:>4}    {result:>5}        {regions}")
            if e.overflow:
                print(f"  超出交接容量 {e.overflow} 份")
            if k == args.detail:
                print(f"  上次留下 {old.record}")
                for j, entry in enumerate(a.log, 1):
                    print(f"  {j:>2} {entry.kind:<7} 保留 {entry.mask} "
                          f"动作 {entry.command} 差额 {entry.error}")
                if a.ready:
                    print(f"  此次用到 {a.learned}")
        s = t
        if s.stopped:
            print("已无可接手的装置。")
            return
    print("本次显示到此，仍有装置可接手。")


if __name__ == "__main__":
    main()
